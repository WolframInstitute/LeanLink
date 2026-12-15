import Lean
import LeanLink.WXF

open Lean Elab

namespace LeanLink.TacticProof

/- Each checkable step is an assignment to an open metavariable. A later
   assignment is a parameter of this step, even when the tactic that made
   it ran inside the current one (for instance an inline induction case).
   Never read the completed theorem's value to fill a missing step. -/

structure TermFrame where
  ctx : ContextInfo
  info : TermInfo

/- A recursive tactic may use a smaller instance of its theorem. Record that
   instance as a local premise of the branch. Only the termination compiler
   may supply a value for the premise at the surrounding match. -/
structure RecPremise where
  id : FVarId
  domain : Expr
  argument : Expr
  pattern : Expr
  replacement : Expr

structure Event where
  id : Nat
  parent : Option Nat
  ctx : ContextInfo
  info : TacticInfo
  enclosing : List MetavarContext
  frame? : Option TermFrame := none
  isFrame : Bool := false
  premises : Array RecPremise := #[]
  recursor? : Option Expr := none

private partial def collectEvents (acc : Array Event) (parent : Option Nat) (ctx : Option ContextInfo)
    (frame : Option TermFrame) :
    InfoTree → Array Event
  | .context info tree => collectEvents acc parent (info.mergeIntoOuter? ctx) frame tree
  | .hole _ => acc
  | .node data children => Id.run do
    let mut acc := acc
    let mut next := parent
    let mut frame := frame
    if let (.ofTermInfo ti, some context) := (data, ctx) then
      if parent.isNone && frame.isNone && !ti.isBinder && ti.expectedType?.isSome then
        frame := some ⟨context, ti⟩
    if let (.ofTacticInfo info, some ctx) := (data, ctx) then
      next := some acc.size
      let outer := match parent.bind (fun k => acc[k]?) with
        | some e => e.info.mctxAfter :: e.ctx.mctx :: e.enclosing
        | none => []
      acc := acc.push { id := acc.size, parent, ctx, info, enclosing := outer, frame? := frame }
    let childCtx := data.updateContext? ctx
    for child in children do
      acc := collectEvents acc next childCtx frame child
    return acc

def events (acc : Array Event) (parent : Option Nat) (ctx : Option ContextInfo) :=
  collectEvents acc parent ctx none

private def span (stx : Syntax) : Json :=
  match stx.getRange? with
  | none => .null
  | some r => Json.arr #[toJson r.start.byteIdx, toJson r.stop.byteIdx]

private def authored (stx : Syntax) : Bool :=
  match stx.getHeadInfo, stx.getTailInfo with
  | .original .., .original .. => stx.getRange?.isSome
  | _, _ => false

private def ids (goals : List MVarId) := goals.map (·.name.toString)

private def Event.record (e : Event) : Json := Json.mkObj [
  ("event", toJson e.id), ("parent", toJson e.parent),
  ("kind", toJson (if e.isFrame then "LeanLink.termContext" else e.info.stx.getKind.toString)),
  ("elaborator", toJson e.info.elaborator.toString),
  ("original", toJson (authored e.info.stx)), ("span", span e.info.stx),
  ("source", toJson (if authored e.info.stx then e.info.stx.getRange?.map fun r =>
    String.Pos.Raw.extract e.ctx.fileMap.source r.start r.stop else none)),
  ("before", toJson (ids e.info.goalsBefore)), ("after", toJson (ids e.info.goalsAfter))
]

private def assigned (m : MetavarContext) (g : MVarId) : Bool :=
  (m.getExprAssignmentCore? g).isSome || (m.getDelayedMVarAssignmentCore? g).isSome

/-- Prefer the actual rule inside rw and the named command inside an indented
    sequence. Preserve synthetic events when no authored event makes the assignment. -/
private def rank (e : Event) : Nat := Id.run do
  let stx := e.info.stx
  let kind := stx.getKind
  if kind == nullKind && stx[0].getKind == `Lean.Parser.Tactic.rwRule then return 6
  if kind == `Lean.Parser.Term.byTactic || kind == `Lean.Parser.Tactic.tacticSeq ||
    kind == `Lean.Parser.Tactic.Conv.convSeq || kind == `Lean.Parser.Tactic.Conv.convSeq1Indented ||
    kind == `Lean.Parser.Tactic.tacticSeq1Indented || kind == `Lean.Parser.Tactic.tacticSeqBracketed then
    return 0
  if kind == nullKind || kind == `Lean.cdot || kind == `Lean.Parser.Tactic.case ||
      kind == `Lean.Parser.Tactic.case' || stx.isAtom then return 1
  if kind == `Lean.Parser.Tactic.tacticRfl then return if authored stx then 4 else 3
  if !authored stx then return 2
  return 4

private abbrev Steps := Std.HashMap MVarId Event

private def stepIndex (entries : Array Event) : Steps := Id.run do
  let mut result : Steps := {}
  for e in entries do
    for g in e.info.goalsBefore do
      if !assigned e.info.mctxBefore g && assigned e.info.mctxAfter g then
        if result[g]?.all (fun old => rank old < rank e) then
          result := result.insert g e
  return result

/-- Look through auxiliary assignments and Lean's delayed abstractions, stopping
    at the first new proof obligations. A branch label or list position is
    never used to guess the identity of a metavariable. -/
private def frontier (steps : Steps) (e : Event) (g : MVarId) : Array MVarId := Id.run do
  let m := e.info.mctxAfter
  let mut todo := #[g]
  let mut seen : Std.HashSet MVarId := {}
  let mut result := #[]
  while let some id := todo.back? do
    todo := todo.pop
    if seen.contains id then continue
    seen := seen.insert id
    if id != g && steps.contains id && (e.isFrame || !(assigned m id && steps[id]?.any (·.id < e.id))) then
      result := result.push id
    else if let some d := m.getDelayedMVarAssignmentCore? id then
      todo := todo.push d.mvarIdPending
    else if let some v := m.getExprAssignmentCore? id then
      todo := todo ++ (v.collectMVars {}).result.reverse
  -- Inline subproofs come before the continuations exposed to the user.
  let order (id : MVarId) : Nat × Nat := if e.info.goalsAfter.contains id then
      (1, e.info.goalsAfter.idxOf id)
    else (0, (steps[id]?.map (·.id)).getD e.id)
  return result.qsort fun x y =>
    let a := order x
    let b := order y
    if a.1 == b.1 then a.2 < b.2 else a.1 < b.1

private def locals (d : MetavarDecl) : Array LocalDecl :=
  d.lctx.foldl (fun ds l => if l.isAuxDecl then ds else ds.push l) #[]

private def localVars (ds : Array LocalDecl) := ds.map fun l => mkFVar l.fvarId

private def arguments (ds : Array LocalDecl) :=
  localVars (ds.filter fun d => d.value?.isNone)

private def binder (d : LocalDecl) : Json := Json.mkObj [
  ("id", toJson d.fvarId.name.toString), ("name", toJson d.userName.toString),
  ("let", toJson d.value?.isSome)
]

private def instantiate (m : MetavarContext) (v : Expr) := (instantiateMVarsCore m v).1

-- A nested tactic may return unification variables to the enclosing one.
-- In particular, conv assigns its new RHS and reflexivity proof on exit.
private def resolve (e : Event) (expr : Expr) : Expr := Id.run do
  let mut term := expr
  for context in e.ctx.mctx :: e.enclosing do
    if !term.hasMVar then break
    term := instantiate context term
  return term

-- Instantiate metavariables in binder types *before* abstracting variables.
-- E.g. the type of the second hypothesis in obtain can still refer to the
-- first hypothesis through a metavariable.
private def closeLocals (e : Event) (m : MetavarContext) (ds : Array LocalDecl) (body : Expr) (lambda : Bool) : Expr :=
  let xs := localVars ds
  ds.size.foldRev (init := body.abstract xs) fun i h b =>
    let l := ds[i]
    let ty := (resolve e (instantiate m l.type)).abstractRange i xs
    if let some value := l.value? then
      mkLet l.userName ty ((resolve e (instantiate m value)).abstractRange i xs) b
    else if lambda then mkLambda l.userName l.binderInfo ty b
    else mkForall l.userName l.binderInfo ty b

private def close (e : Event) (m : MetavarContext) (d : MetavarDecl) (body : Expr) (lambda : Bool) : Expr :=
  closeLocals e m (locals d) body lambda

private def closedType (e : Event) (m : MetavarContext) (d : MetavarDecl) : Expr :=
  close e m d (resolve e (instantiate m d.type)) false

private def hexDigit (n : UInt8) : UInt8 := if n < 10 then 48 + n else 87 + n

private def wxfHex (expr : Expr) : String := Id.run do
  let bytes := WXF.serialize (WXF.exprToSharedWXF expr)
  let mut result := ByteArray.emptyWithCapacity (2 * bytes.size)
  for byte in bytes do
    result := (result.push (hexDigit (byte / 16))).push (hexDigit (byte % 16))
  return String.fromUTF8! result

private def encoded (v : Expr) : Json := Json.mkObj [
  ("wxfHex", toJson (wxfHex v)),
  ("constants", toJson (v.getUsedConstants.map Name.toString)),
  ("holes", toJson ((v.collectMVars {}).result.map (·.name.toString)))
]

private def requireClosed (id : MVarId) (what : String) (term : Expr) : Except String Unit := do
  if term.hasFVar then throw s!"{id.name}: free variable in {what}: {(collectFVars {} term).fvarIds.map (·.name)}"
  if term.hasExprMVar then throw s!"{id.name}: unsolved goals in {what}: {(term.collectMVars {}).result.map (·.name)}"
  if term.hasLevelMVar then throw s!"{id.name}: unsolved universes in {what}"
  if term.hasLooseBVars then throw s!"{id.name}: loose bound variables in {what}"
  if term.hasSorry then throw s!"{id.name}: admitted {what}"

/-- Replace each open child with a distinct marker *before* instantiation.
    Lean's own substitution handles delayed mvars under lets and lambdas.
    A marker receives the local hypotheses visible at that occurrence. -/
private def liftChildren (m : MetavarContext) (d : MetavarDecl)
    (children : Array (MVarId × MetavarDecl)) (reuse : Bool) : MetavarContext × Array Nat := Id.run do
  let mut m := m
  let mut prefixes := #[]
  let parent := locals d
  for (id, child) in children do
    let ds := locals child
    let shared := if reuse && (ds.take parent.size).map (·.fvarId) == parent.map (·.fvarId) then parent.size else 0
    prefixes := prefixes.push shared
    let value := mkAppN (mkFVar ⟨id.name⟩) (arguments (ds.extract shared ds.size))
    m := { m with eAssignment := m.eAssignment.insert id value, dAssignment := m.dAssignment.erase id }
  return (m, prefixes)

private def getGoal (steps : Steps) (g : MVarId) : Except String (Event × MetavarDecl) := do
  let some e := steps[g]? | throw s!"{g.name}: missing assignment"
  let some decl := e.info.mctxBefore.findDecl? g | throw s!"{g.name}: missing context"
  let lctx := e.premises.foldl (fun lctx p => lctx.mkLocalDecl p.id p.id.name p.domain) decl.lctx
  return (e, { decl with lctx })

private abbrev Edges := Std.HashMap MVarId (Array MVarId)

/-- Some elaborators (calc and conv, for example) substitute an inner proof
    before saving the outer assignment. Find its enclosing event. Only an
    occurrence of the very same expression can become an additional link. -/
private def inlineCandidates (entries : Array Event) (steps : Steps) (root : MVarId) : Edges := Id.run do
  let mut owners : Std.HashMap Nat MVarId := {}
  let mut linked : Std.HashSet MVarId := {}
  for (g, e) in steps do
    if e.info.goalsBefore.head? == some g then owners := owners.insert e.id g
    for k in frontier steps e g do linked := linked.insert k
  let parents := entries.foldl (fun (map : Std.HashMap Nat (Option Nat)) e =>
    map.insert e.id e.parent) {}
  let mut result : Edges := {}
  for e in entries do
    let some g := e.info.goalsBefore.head? | continue
    if g == root || linked.contains g || owners[e.id]? != some g then continue
    let mut parent := e.parent
    while let some id := parent do
      if let some k := owners[id]? then
        if k != g then
          result := result.insert k ((result[k]?.getD #[]).push g)
          break
      parent := parents[id]?.join
  return result

private def finish (e : Event) (expr : Expr) : Expr :=
  resolve e (instantiate e.info.mctxAfter expr)

private def focusTerm (e : Event) (g : MVarId) : Expr :=
  finish e (mkMVar g)

private def refactor (expr : Expr) (value : Expr) (replacement : Expr) : Expr :=
  expr.replace fun x => if x.consumeMData == value.consumeMData then some replacement else none

/-- Quantify over a step's premises. A premise can depend on a later
    premise, as in `apply Exists.intro`. Put dependencies first in this
    telescope only. Do not change the order of the actual Lean goals. -/
private def telescope (g : MVarId) (steps : Steps) (m : MetavarContext)
    (pending : Array MVarId) (body ty : Expr) : Except String (Expr × Expr × Array MVarId × Nat) := do
  let mut domains : Std.HashMap MVarId Expr := {}
  let mut dependencies : Std.HashSet MVarId := {}
  for id in pending do
    let (next, child) ← getGoal steps id
    let domain := closedType next m child
    domains := domains.insert id domain
    for f in (collectFVars {} domain).fvarIds do
      dependencies := dependencies.insert ⟨f.name⟩
  let mut remaining := pending.filter dependencies.contains
  let mut sorted := #[]
  while !remaining.isEmpty do
    let some id := remaining.find? (fun id => domains[id]?.any fun dom =>
      !remaining.any (fun k => dom.containsFVar ⟨k.name⟩)) |
      throw s!"{g.name}: cyclic premise types"
    sorted := sorted.push id
    remaining := remaining.filter (· != id)
  let order := sorted ++ pending.filter (!dependencies.contains ·)
  let mut proof := body
  let mut target := ty
  for id in order.reverse do
    let some domain := domains[id]? | throw s!"{id.name}: absent premise"
    let x := mkFVar ⟨id.name⟩
    proof := mkLambda id.name .default domain (proof.abstract #[x])
    target := mkForall id.name .default domain (target.abstract #[x])
  requireClosed g "lifted assignment" proof
  requireClosed g "lifted type" target
  return (proof, target, order, sorted.size)

private def proofStep (steps : Steps) (inlined : Edges) (g : MVarId) : Except String (Json × Array MVarId) := do
  let (e, d) ← getGoal steps g
  let m := e.info.mctxAfter
  let mut pending := frontier steps e g
  let mut pieces := #[]
  for id in (inlined[g]?.getD #[]) do
    let (inner, child) ← getGoal steps id
    let own := (locals child).filter fun l => !d.lctx.contains l.fvarId
    let value := (focusTerm inner id).abstract (localVars own)
    let marker := mkFVar ⟨id.name⟩
    if (refactor (focusTerm e g) value marker).containsFVar ⟨id.name⟩ then
      pieces := pieces.push (id, value, localVars own)
  pending := (pieces.map (·.1)) ++ pending
  let children ← pending.mapM fun k => do return (k, (← getGoal steps k).2)
  let ty := closedType e m d
  requireClosed g "target" ty
  let vars := localVars (locals d)
  let markers := pending.map fun id => mkFVar ⟨id.name⟩
  let (localM, shared) := liftChildren m d children e.recursor?.isNone
  let (fullM, _) := liftChildren m d children false
  let body (masked : MetavarContext) := Id.run do
    if let some recursor := e.recursor? then
      return mkAppN (mkAppN recursor markers) (arguments (locals d))
    let mut expr := resolve e (instantiate masked (mkMVar g))
    for (id, value, extra) in pieces do
      if let some term := masked.getExprAssignmentCore? id then
        expr := refactor expr value (term.abstract extra)
    for premise in e.premises do
      expr := refactor expr premise.pattern premise.replacement
    return expr
  let v := body localM
  let raw := (v.replaceFVars markers (pending.map mkMVar)).abstract vars
  if raw.hasFVar || raw.hasLevelMVar then throw s!"{g.name}: unresolved local or universe in assignment"
  if raw.hasSorry then throw s!"{g.name}: admitted assignment"
  let used := (raw.collectMVars {}).result
  if used.size != pending.size || !pending.all used.contains then
    throw s!"{g.name}: expected {pending.map (·.name)}, found {used.map (·.name)}"
  -- A second representation checks the same assignment as a closed implication
  -- between telescopes. It has no proof dependencies on the later goals.
  let (closed, liftedType, order, fixed) ← telescope g steps fullM pending
    (close e m d (body fullM) true) ty
  let obligations ← children.mapM fun (id, child) => do
    let (next, _) ← getGoal steps id
    -- Keep siblings open in a dependent goal. All other unification variables
    -- must be resolved, even when Lean determined their value in a later step.
    let scope := closedType next localM child
    let scope := scope.replaceFVars markers (pending.map mkMVar)
    if scope.hasFVar || scope.hasLevelMVar || scope.hasLooseBVars then
      throw s!"{id.name}: invalid child telescope"
    return encoded scope
  return (Json.mkObj [
    ("id", toJson g.name.toString), ("event", toJson e.id),
    ("case", toJson (if d.userName.isAnonymous then none else some d.userName.toString)),
    ("locals", Json.arr ((locals d).map binder)), ("target", encoded ty),
    ("children", toJson (pending.map (·.name.toString))), ("inherited", toJson shared),
    ("assignment", encoded raw), ("lifted", encoded closed), ("obligations", Json.arr obligations),
    ("inlined", toJson (pieces.map (·.1.name.toString))),
    ("liftedType", encoded liftedType), ("parameters", toJson (order.map (·.name.toString))),
    ("dependencies", toJson fixed), ("recursive", toJson e.recursor?.isSome),
    ("recursivePremises", toJson (e.premises.map (·.id.name.toString)))
  ], pending)

/-- For a proof such as `⟨by t, by u⟩` the entry point is the surrounding
    expression recorded by the elaborator. It still has the actual holes,
    including delayed abstractions under lambdas and match alternatives.
    Never take a completed declaration for the outer assignment. -/
private def withTermFrame (group : Array Event) : Array Event := Id.run do
  let some outer := group.find? (fun e => e.info.stx.getKind == `Lean.Parser.Term.byTactic) |
    return group
  let some frame := outer.frame? | return group
  let some type := frame.info.expectedType? | return group
  if frame.info.expr.consumeMData.isMVar then return group
  let some g := outer.info.goalsBefore.head? | return group
  let some d := outer.info.mctxBefore.findDecl? g | return group
  let root : MVarId := ⟨`_leanLinkTermContext⟩
  let decl := { d with lctx := frame.info.lctx, type, userName := .anonymous }
  let m := frame.ctx.mctx
  let before := { m with decls := m.decls.insert root decl }
  let after := { before with eAssignment := before.eAssignment.insert root frame.info.expr }
  let goals := group.filterMap fun e =>
    if e.parent.isNone && e.info.stx.getKind == `Lean.Parser.Term.byTactic then
      e.info.goalsBefore.head? else none
  let tactic := { outer.info with
    stx := frame.info.stx, elaborator := frame.info.elaborator
    goalsBefore := [root], goalsAfter := goals.toList, mctxBefore := before, mctxAfter := after }
  let event := { outer with
    id := (group.back?.map (·.id + 1)).getD 0
    info := tactic, ctx := frame.ctx, isFrame := true, frame? := none }
  return group.push event

/- Collect the calls in the assignment at this goal, stopping before
   any argument that is itself another open obligation. A premise may
   depend on hypotheses introduced since entering the branch. -/
private def callsAt (steps : Steps) (goal : MVarId) (branch : MetavarDecl) (self : FVarId) :
    IO (Array RecPremise) := do
  let (e, d) ← IO.ofExcept (getGoal steps goal)
  let children ← (frontier steps e goal).mapM fun id => do
    return (id, (← IO.ofExcept (getGoal steps id)).2)
  let m := (liftChildren e.info.mctxAfter d children false).1
  let mut v := resolve e (instantiate m (mkMVar goal))
  let mut result := #[]
  let extra := (locals d).filter fun l => !branch.lctx.contains l.fvarId
  while v.containsFVar self do
    -- simp can use an eta-expanded lemma, e.g.
    -- (fun a n => self a n) a k. Keep the original application as the
    -- substitution site and expose its arguments to the termination check.
    let some call := v.find? (fun sub => sub.isApp && sub.getAppFn.containsFVar self &&
      !sub.hasLooseBVars && !sub.hasMVar && sub.headBeta.consumeMData.getAppFn.consumeMData == mkFVar self &&
      (collectFVars {} sub).fvarIds.all d.lctx.contains) |
        throw (IO.userError s!"{goal.name}: cannot abstract this recursive call")
    let ty ← e.ctx.runMetaM d.lctx (Meta.inferType call)
    let id : FVarId := ⟨.num (.str goal.name "_recPremise") result.size⟩
    let domain := closeLocals e m extra (resolve e ty) false
    let argument := closeLocals e m extra call.headBeta.consumeMData true
    let replacement := mkAppN (mkFVar id) (arguments extra)
    result := result.push { id, domain, argument, pattern := call, replacement }
    v := refactor v call replacement
  return result

/-- Only inline definitions produced in the private environment for the
    branch-parameterized recursion rule. Never unfold an existing theorem. -/
private partial def expandRule (base generated : Environment) (term : Expr)
    (active : List Name := []) : Except String Expr := do
  let mut result := term
  for c in term.getUsedConstants do
    if base.contains c then continue
    if active.contains c then throw s!"recursive auxiliary declaration {c}"
    let some info := generated.find? c | throw s!"unknown auxiliary declaration {c}"
    let some value := info.value? true | throw s!"opaque auxiliary declaration {c}"
    let value ← expandRule base generated value (c :: active)
    result := result.replace fun
      | .const n levels => if n == c then some (value.instantiateLevelParams info.levelParams levels) else none
      | _ => none
  return result

/-- Give Lean's own structural / well-founded recursion compiler only the
    match, with a parameter in place of each tactic block. The output must
    be a function of those parameters, independent of the target theorem. -/
private def recursionRule (env : Environment) (levels : List Name) (steps : Steps)
    (root : MVarId) (self : FVarId) (targets : Array MVarId) : IO Expr := do
  let (e, d) ← IO.ofExcept (getGoal steps root)
  let some original := e.ctx.parentDecl? | throw (IO.userError "missing recursive declaration")
  let name := original ++ `_leanLinkBranchRule
  if env.contains name then throw (IO.userError "recursion rule name already in use")
  let mut m := e.info.mctxAfter
  let mut params := #[]
  for id in targets do
    let (next, child) ← IO.ofExcept (getGoal steps id)
    let some old := next.info.mctxBefore.findDecl? id | throw (IO.userError "missing branch")
    let domain := closedType next next.info.mctxAfter child
    IO.ofExcept (requireClosed id "recursive branch type" domain)
    params := params.push (id, domain)
    let value := mkAppN (mkFVar ⟨id.name⟩) (arguments (locals old) ++ next.premises.map (·.argument))
    m := { m with eAssignment := m.eAssignment.insert id value, dAssignment := m.dAssignment.erase id }
  let placeholders := targets.map fun k => mkFVar ⟨k.name⟩
  -- The local recursion variable already lives under any section variables.
  -- Our new rule closes that telescope, while keeping the theorem's ordinary
  -- parameters (introduced *after* the recursion variable) at the call site.
  let some decl := d.lctx.find? self | throw (IO.userError "missing recursion variable")
  let sectionVars := arguments ((locals d).filter fun l => l.index < decl.index)
  let recursive := mkAppN (mkConst name (levels.map mkLevelParam)) (placeholders ++ sectionVars)
  let assignment := resolve e (instantiate m (mkMVar root))
  let replaced := assignment.replace fun sub =>
    if sub.consumeMData == mkFVar self then some recursive else none
  let mut value := close e m d replaced true
  let mut type := closedType e m d
  for (id, domain) in params.reverse do
    let hole := mkFVar ⟨id.name⟩
    if !value.containsFVar ⟨id.name⟩ then throw (IO.userError "unused recursion premise")
    value := mkLambda id.name .default domain (value.abstract #[hole])
    type := mkForall id.name .default domain type
  IO.ofExcept (requireClosed root "recursive context" value)
  IO.ofExcept (requireClosed root "recursion rule type" type)
  let pre : PreDefinition := {
    ref := e.info.stx, kind := .theorem, levelParams := levels, modifiers := {}
    declName := name, binders := .missing, type, value, termination := TerminationHints.none }
  let ctx := { e.ctx with env, options := Elab.async.set e.ctx.options false }
  let generated ← ctx.runMetaM {} do
    Term.TermElabM.run' (addPreDefinitions ({}, #[]) #[pre])
    let messages ← Core.getMessageLog
    if messages.hasErrors then
      let errors ← messages.toList.mapM fun message => message.toString
      throwError "{String.intercalate "\n" errors}"
    getEnv
  let some rule := generated.find? name | throw (IO.userError "no recursion rule produced")
  let some proof := rule.value? true | throw (IO.userError "no compiled recursion rule")
  let result ← IO.ofExcept (expandRule env generated proof)
  IO.ofExcept (requireClosed root "compiled recursion rule" result)
  if result.getUsedConstants.contains original then throw (IO.userError "circular recursion rule")
  return result

private def prepareRecursion (env : Environment) (levels : List Name)
    (entries : Array Event) (original : Steps) : IO Steps := do
  let some entry := entries.find? (·.isFrame) | return original
  let some root := entry.info.goalsBefore.head? | return original
  let (_, d) ← IO.ofExcept (getGoal original root)
  let full := focusTerm entry root
  let aux := d.lctx.foldl (fun (ids : Array FVarId) l =>
    if l.isAuxDecl && full.containsFVar l.fvarId then ids.push l.fvarId else ids) #[]
  if aux.isEmpty then return original
  if aux.size != 1 then throw (IO.userError "mutually recursive clauses require a joint recursion rule")
  let self := aux[0]!
  let branches := frontier original entry root
  let mut steps := original
  for branch in branches do
    let (_, base) ← IO.ofExcept (getGoal original branch)
    let mut todo := #[branch]
    let mut seen : Std.HashSet MVarId := {}
    let mut edges : Edges := {}
    let mut calls := #[]
    while let some id := todo.back? do
      todo := todo.pop
      if seen.contains id then continue
      seen := seen.insert id
      let (e, _) ← IO.ofExcept (getGoal original id)
      let children := frontier original e id
      edges := edges.insert id children
      todo := todo ++ children.reverse
      for call in (← callsAt original id base self) do calls := calls.push (id, call)
    for (id, call) in calls do
      let mut users : Std.HashSet MVarId := {id}
      let mut changed := true
      while changed do
        changed := false
        for (parent, children) in edges do
          if !users.contains parent && children.any users.contains then
            users := users.insert parent
            changed := true
      for user in users do
        let some event := steps[user]? | throw (IO.userError "missing recursive assignment")
        steps := steps.insert user { event with premises := event.premises.push call }
  let compiled ← recursionRule env levels steps root self branches
  return steps.insert root { entry with recursor? := some compiled }

/-- Follow the assignment graph from the goal that Lean started for this by-block. -/
private def plan (entries : Array Event) (steps : Steps) : Except String (MVarId × Array Json) := do
  let some outer := entries.find? (·.isFrame) <|>
      entries.find? (fun e => e.info.stx.getKind == `Lean.Parser.Term.byTactic) |
    throw "no tactic proof"
  let some root := outer.info.goalsBefore.head? | throw "no entry goal"
  let inlined := inlineCandidates entries steps root
  let mut todo := #[root]
  let mut seen : Std.HashSet MVarId := {}
  let mut result := #[]
  while let some g := todo.back? do
    todo := todo.pop
    if seen.contains g then continue
    seen := seen.insert g
    let (step, children) ← proofStep steps inlined g
    result := result.push step
    todo := todo ++ children.reverse
  if outer.isFrame then
    if outer.info.goalsAfter.isEmpty || !outer.info.goalsAfter.all seen.contains then
      throw "a surrounding expression did not preserve all of its tactic holes"
  return (root, result)

def write (out : IO.FS.Handle) (env : Environment) (entries : Array Event)
    (command : Syntax) (names : Array String) (evidence : Event → IO Json := fun _ => pure .null) : IO Nat := do
  let mut count := 0
  let mut visited : Std.HashSet Name := {}
  for entry in entries do
    let some name := entry.ctx.parentDecl? | continue
    if visited.contains name then continue
    visited := visited.insert name
    if !names.isEmpty && !names.contains name.toString then continue
    let some (.thmInfo theoremInfo) := env.find? name | continue
    let group := withTermFrame (entries.filter (·.ctx.parentDecl? == some name))
    let details ← group.filterMapM fun event => do
      let value ← evidence event
      return if value == .null then none else some (Json.mkObj [
        ("event", toJson event.id), ("simpEvidence", value)])
    let header := [
      ("record", toJson "proof"), ("name", toJson name.toString), ("commandSpan", span command),
      ("type", encoded theoremInfo.type), ("universes", toJson (theoremInfo.levelParams.map Name.toString)),
      ("events", Json.arr (group.map Event.record)), ("evidence", Json.arr details)
    ]
    let prepared ← try
        let steps ← prepareRecursion env theoremInfo.levelParams group (stepIndex group)
        pure (plan group steps)
      catch err => pure (.error err.toString)
    let body := match prepared with
      | .error msg => [("error", toJson msg)]
      | .ok (root, steps) => [("root", toJson root.name.toString), ("steps", Json.arr steps)]
    out.putStrLn (Json.mkObj (header ++ body)).compress
    count := count + 1
  return count

end LeanLink.TacticProof
