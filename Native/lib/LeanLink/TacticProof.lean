import Lean
import LeanLink.WXF
import LeanLink.EnvStore

open Lean Elab

namespace LeanLink.TacticProof

/- Each checkable step is an assignment to an open metavariable. A later
   assignment is a parameter of this step, even when the tactic that made
   it ran inside the current one (for instance an inline induction case).
   Never read the completed theorem's value to fill a missing step. -/

-- Lean's case selector compares the user-visible part of the name.
-- Recreating a hygienic name such as pos._@.Module._hyg.35 via toName
-- loses the tag. Identity and dependency checks use the goal IDs.
private def caseLabel (d : MetavarDecl) : Option String :=
  let n := d.userName.eraseMacroScopes
  if n.isAnonymous then none else some n.toString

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
  callee? : Option Name := none

structure Event where
  id : Nat
  parent : Option Nat
  ctx : ContextInfo
  info : TacticInfo
  enclosing : List MetavarContext
  frame? : Option TermFrame := none
  isFrame : Bool := false
  expansion : Array Nat := #[]
  premises : Array RecPremise := #[]
  recursor? : Option Expr := none
  mutualNames : Array Name := #[]
  localLevels : Std.HashMap Name (List Level) := {}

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

/-- Goal and local IDs in a proof record are scoped to that theorem. Lean's
    name supply also counts *failed* attempts, and a process-wide search
    cache (e.g. for rw?) can change the count between elaborations. Number
    IDs in first-observation order. Apply the same bijection to the edges,
    telescopes and WXF references, never to source, constants or user names. -/
structure RecordNames where
  goals : Std.HashMap MVarId Name := {}
  binders : Std.HashMap FVarId Name := {}

def RecordNames.goal (ns : RecordNames) (id : MVarId) := ns.goals[id]?.getD id.name

private def RecordNames.binderName (ns : RecordNames) (id : FVarId) :=
  ns.binders[id]?.getD id.name

def RecordNames.term (ns : RecordNames) (term : Expr) : Expr :=
  if ns.goals.isEmpty || (!term.hasFVar && !term.hasExprMVar) then term else
  term.replace fun
    | .mvar g => some (mkMVar ⟨ns.goal g⟩)
    | .fvar f => some (mkFVar ⟨ns.binderName f⟩)
    | e => if e.hasFVar || e.hasExprMVar then none else some e

private def recordNames (entries : Array Event) : RecordNames := Id.run do
  let mut goals : Std.HashMap MVarId Name := {}
  let mut binders : Std.HashMap FVarId Name := {}
  for e in entries do
    for (openGoals, mctx) in [(e.info.goalsBefore, e.info.mctxBefore),
                              (e.info.goalsAfter, e.info.mctxAfter)] do
      for g in openGoals do
        if !goals.contains g then
          goals := goals.insert g (Name.num `_leanLinkGoal goals.size)
        if let some d := mctx.findDecl? g then
          for l in d.lctx do
            if !binders.contains l.fvarId then
              binders := binders.insert l.fvarId (Name.num `_leanLinkLocal binders.size)
    for p in e.premises do
      if !binders.contains p.id then
        binders := binders.insert p.id (Name.num `_leanLinkLocal binders.size)
  return { goals, binders }

private def RecordNames.id (ns : RecordNames) (g : MVarId) := (ns.goal g).toString

private def Event.record (ns : RecordNames) (e : Event) : Json := Json.mkObj [
  ("event", toJson e.id), ("parent", toJson e.parent),
  ("kind", toJson (if e.isFrame then "LeanLink.termContext" else e.info.stx.getKind.toString)),
  ("elaborator", toJson e.info.elaborator.toString),
  ("original", toJson (authored e.info.stx)), ("span", span e.info.stx),
  ("source", toJson (if authored e.info.stx then e.info.stx.getRange?.map fun r =>
    String.Pos.Raw.extract e.ctx.fileMap.source r.start r.stop else none)),
  ("before", toJson (e.info.goalsBefore.map ns.id)), ("after", toJson (e.info.goalsAfter.map ns.id))
]

private def assigned (m : MetavarContext) (g : MVarId) : Bool :=
  (m.getExprAssignmentCore? g).isSome || (m.getDelayedMVarAssignmentCore? g).isSome

/-- A failing try/first alternative can leave a complete subtree in the
    InfoTree. Its children saw real assignments in their own snapshots,
    but the enclosing tactic restored those goals or assigned them
    differently. Discard the whole abandoned subtree. Otherwise a failed
    attempt can outrank the tactic that actually solved the goal. The
    unfiltered event trace remains available through the v1 interface. -/
private def committedEvents (entries : Array Event) : Array Event := Id.run do
  let mut excluded : Std.HashSet Nat := {}
  let mut accepted := #[]
  for e in entries do
    if let some parent := e.parent.bind (fun k => entries[k]?) then
      if excluded.contains parent.id || e.info.goalsBefore.any (fun g =>
          parent.info.goalsBefore.contains g && !assigned e.info.mctxBefore g &&
          assigned e.info.mctxAfter g &&
          (!assigned parent.info.mctxAfter g ||
            e.info.mctxAfter.getExprAssignmentCore? g != parent.info.mctxAfter.getExprAssignmentCore? g)) then
        excluded := excluded.insert e.id
        continue
    accepted := accepted.push e
  return accepted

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
  -- The successful alternative owns the assignment. The enclosing choice
  -- still belongs to the source trace, including its failed alternatives.
  if kind == `Lean.Parser.Tactic.first || kind == `Lean.Parser.Tactic.tacticTry_ ||
      kind == `Lean.Parser.Tactic.allGoals || kind == `Lean.Parser.Tactic.anyGoals then
    return if authored stx then 3 else 1
  if kind == `Lean.Parser.Tactic.tacticRfl then return if authored stx then 4 else 3
  if !authored stx then return 2
  return 4

/-- Lean's expandEval records the selected macro declaration as the
    tactic elaborator, even when there is no separate MacroExpansionInfo. -/
def Event.isMacro (e : Event) : Bool :=
  (macroAttribute.getEntries e.ctx.env e.info.stx.getKind).any fun m =>
    m.declName == e.info.elaborator

/-- Macros can generate a tactic tree. Solvers can also run tactics on
    private goals, then reuse just some of their results. For example
    linarith can check the same coefficient with norm_num several times.
    There need not be a distinct occurrence in the proof for each check.
    Preserve the events, but check the assignment to the user's goal at
    the command boundary. For solvers require that the main goal closes,
    its siblings stay in order and the subchecks work on private goals.
    Always keep explicit nested tactics, by-blocks and rewrite rules. -/
private def sourceSteps (entries : Array Event) : Array Event := Id.run do
  let mut owners : Std.HashMap Nat Nat := {}
  let mut children : Std.HashMap Nat (Array Nat) := {}
  let mut inputs : Std.HashMap Nat (List MVarId) := {}
  let mut detailed : Std.HashSet Nat := {}
  for e in entries do
    if let some k := e.parent.bind (fun id => owners[id]?) then
      let touchesInput := inputs[k]?.any fun goals =>
        e.info.goalsBefore.any goals.contains || e.info.goalsAfter.any goals.contains
      if authored e.info.stx || rank e == 6 || e.isFrame || touchesInput then
        detailed := detailed.insert k
      else
        owners := owners.insert e.id k
        children := children.insert k ((children[k]?.getD #[]).push e.id)
    if rank e == 4 && authored e.info.stx &&
        e.info.goalsBefore.any (fun g => !assigned e.info.mctxBefore g && assigned e.info.mctxAfter g) then
      if e.isMacro then
        owners := owners.insert e.id e.id
      else if let g :: rest := e.info.goalsBefore then
        if e.info.goalsAfter == rest && assigned e.info.mctxAfter g then
          owners := owners.insert e.id e.id
          inputs := inputs.insert e.id e.info.goalsBefore
  let mut selected := #[]
  for e in entries do
    let some owner := owners[e.id]? |
      selected := selected.push e
      continue
    if detailed.contains owner then
      selected := selected.push e
    else if owner == e.id then
      selected := selected.push { e with expansion := children[e.id]?.getD #[] }
  return selected

private abbrev Steps := Std.HashMap MVarId Event

private def stepIndex (entries : Array Event) : Steps := Id.run do
  let mut result : Steps := {}
  for e in sourceSteps entries do
    for g in e.info.goalsBefore do
      if !assigned e.info.mctxBefore g && assigned e.info.mctxAfter g then
        if result[g]?.all (fun old => rank old < rank e) then
          result := result.insert g e
  return result

/-- Look through auxiliary assignments and Lean's delayed abstractions, stopping
    at the first new proof obligations. A branch label or list position is
    never used to guess the identity of a metavariable. -/
private def frontierWithContext (steps : Steps) (e : Event) (g : MVarId) :
    Array MVarId × MetavarContext := Id.run do
  let mut m := e.info.mctxAfter
  let mut todo := #[g]
  let mut seen : Std.HashSet MVarId := {}
  let mut result := #[]
  while let some id := todo.back? do
    todo := todo.pop
    if seen.contains id then continue
    seen := seen.insert id
    if id != g && steps.contains id && (e.isFrame || !(assigned m id && steps[id]?.any (·.id < e.id))) then
      result := result.push id
      continue
    -- A tactic can change the goals returned by a nested tactic without
    -- emitting another TacticInfo. For example, split_ifs simplifies each
    -- branch of its internal by_cases. Follow just those intermediate
    -- assignments, stopping at the first event-owned holes. Mask them in
    -- this same context before instantiating the parent.
    if !assigned m id then
      for outer in e.ctx.mctx :: e.enclosing do
        if let some d := outer.getDelayedMVarAssignmentCore? id then
          m := { m with dAssignment := m.dAssignment.insert id d }
          break
        if let some v := outer.getExprAssignmentCore? id then
          m := { m with eAssignment := m.eAssignment.insert id v }
          break
    if let some d := m.getDelayedMVarAssignmentCore? id then
      todo := todo.push d.mvarIdPending
    else if let some v := m.getExprAssignmentCore? id then
      todo := todo ++ (v.collectMVars {}).result.reverse
  -- Inline subproofs come before the continuations exposed to the user.
  let order (id : MVarId) : Nat × Nat := if e.info.goalsAfter.contains id then
      (1, e.info.goalsAfter.idxOf id)
    else (0, (steps[id]?.map (·.id)).getD e.id)
  let pending := result.qsort fun x y =>
    let a := order x
    let b := order y
    if a.1 == b.1 then a.2 < b.2 else a.1 < b.1
  return (pending, m)

private def frontier (steps : Steps) (e : Event) (g : MVarId) : Array MVarId :=
  (frontierWithContext steps e g).1

private def locals (d : MetavarDecl) : Array LocalDecl :=
  d.lctx.foldl (fun ds l => if l.isAuxDecl then ds else ds.push l) #[]

private def localVars (ds : Array LocalDecl) := ds.map fun l => mkFVar l.fvarId

private def arguments (ds : Array LocalDecl) :=
  localVars (ds.filter fun d => d.value?.isNone)

private def binder (ns : RecordNames) (d : LocalDecl) : Json := Json.mkObj [
  ("id", toJson (ns.binderName d.fvarId).toString), ("name", toJson d.userName.toString),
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
  return finishLocalLevels e.localLevels term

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
  -- Local abstraction and substitution may build equal subexpressions
  -- at different addresses. WXF uses pointer identity, so restore exact
  -- structural sharing first. This preserves binders and universe names.
  let bytes := WXF.serialize (WXF.exprToSharedWXF (ShareCommon.shareCommon' expr))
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
    let pre := ds.take parent.size
    -- rename_i can keep a local's id while changing its accessibility.
    -- A let cleared to an assumption is likewise a new telescope.
    let same := reuse && pre.size == parent.size && (pre.zip parent).all fun (x, y) =>
      x.fvarId == y.fvarId && x.userName == y.userName && x.binderInfo == y.binderInfo &&
        x.value?.isSome == y.value?.isSome
    let shared := if same then parent.size else 0
    prefixes := prefixes.push shared
    let value := mkAppN (mkFVar ⟨id.name⟩) (arguments (ds.extract shared ds.size))
    m := { m with eAssignment := m.eAssignment.insert id value, dAssignment := m.dAssignment.erase id }
  return (m, prefixes)

-- Lean marks the local function introduced by `let rec` as an auxiliary
-- declaration, just as it marks the theorem being defined. The former
-- is a binder of the continuation: the parent supplies the elaborated
-- helper (and any captured arguments) to that lambda. Keep it in the
-- telescope. Never turn a reference to the theorem into a hypothesis.
private def continuationContext (e : Event) (ctx : LocalContext) : LocalContext := Id.run do
  let some owner := e.ctx.parentDecl? | return ctx
  let mut result := ctx
  for (id, name) in ctx.auxDeclToFullName.toList do
    if name != owner && owner.isPrefixOf name then
      result := result.setKind id .default
  return result

private def getGoal (steps : Steps) (g : MVarId) : Except String (Event × MetavarDecl) := do
  let some e := steps[g]? | throw s!"{g.name}: missing assignment"
  let some decl := e.info.mctxBefore.findDecl? g | throw s!"{g.name}: missing context"
  let context := continuationContext e decl.lctx
  let lctx := e.premises.foldl (fun lctx p => lctx.mkLocalDecl p.id p.id.name p.domain) context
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

-- A shared expression can represent two separate source holes, as in
-- And.intro (by exact h) (by exact h). Expr.replace memoizes its result
-- on the DAG. Split just the paths to those repeated occurrences, in the
-- same left-to-right order as the child events. The final coverage check
-- still rejects a missing occurrence.
private partial def splitOccurrence (fromId : FVarId) (into : Expr) (e : Expr) : StateM Bool Expr := do
  if (← get) || !e.containsFVar fromId then return e
  if e.isFVarOf fromId then
    set true
    return into
  e.traverseChildren (splitOccurrence fromId into)

private def insertPieces (e : Expr) (pieces : Array (MVarId × Expr × Array Expr))
    (masked : MetavarContext) : Expr := Id.run do
  if pieces.isEmpty then return e
  let mut slots : Std.HashMap Expr FVarId := {}
  let mut args : Std.HashMap FVarId Expr := {}
  for (id, value, extra) in pieces do
    let some term := masked.getExprAssignmentCore? id | continue
    let key : FVarId := ⟨id.name⟩
    slots := slots.insert value.consumeMData key
    args := args.insert key (term.abstract extra)
  -- First mark the original positions. Substituting an application of
  -- a lifted hole must never introduce matches for the next value.
  let mut body := e.replace fun x => slots[x.consumeMData]?.map mkFVar
  if slots.size < args.size then
    for (id, value, _) in pieces do
      let some last := slots[value.consumeMData]? | continue
      let key : FVarId := ⟨id.name⟩
      if last != key then
        body := ((splitOccurrence last (mkFVar key) body).run false).1
  return body.replace fun x =>
    match x with
    | .fvar id => args[id]?
    | _ => none

/-- Quantify over a step's premises. A premise can depend on a later
    premise, as in `apply Exists.intro`. Put dependencies first in this
    telescope only. Do not change the order of the actual Lean goals. -/
private def telescope (ns : RecordNames) (g : MVarId) (steps : Steps) (m : MetavarContext)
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
    proof := mkLambda (ns.goal id) .default domain (proof.abstract #[x])
    target := mkForall (ns.goal id) .default domain (target.abstract #[x])
  requireClosed g "lifted assignment" proof
  requireClosed g "lifted type" target
  return (proof, target, order, sorted.size)

private def proofStep (ns : RecordNames) (steps : Steps) (inlined : Edges) (g : MVarId) : Except String (Json × Array MVarId) := do
  let (e, d) ← getGoal steps g
  let (initial, m) := if e.mutualNames.isEmpty then frontierWithContext steps e g
    else (e.info.goalsAfter.toArray, e.info.mctxAfter)
  let mut pending := initial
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
    let mut expr := insertPieces (resolve e (instantiate masked (mkMVar g))) pieces masked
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
  let (closed, liftedType, order, fixed) ← telescope ns g steps fullM pending
    (close e m d (body fullM) true) ty
  let obligations ← children.mapM fun (id, child) => do
    let (next, _) ← getGoal steps id
    -- Keep siblings open in a dependent goal. All other unification variables
    -- must be resolved, even when Lean determined their value in a later step.
    let scope := closedType next localM child
    let scope := scope.replaceFVars markers (pending.map mkMVar)
    if scope.hasFVar || scope.hasLevelMVar || scope.hasLooseBVars then
      throw s!"{id.name}: invalid child telescope"
    return encoded (ns.term scope)
  let recInfo := if e.mutualNames.isEmpty then [] else [("mutual", toJson (e.mutualNames.map Name.toString))]
  let recInfo := if e.expansion.isEmpty then recInfo else ("expansion", toJson e.expansion) :: recInfo
  let calls := e.premises.filterMap fun p => p.callee?.map fun c =>
    Json.mkObj [("premise", toJson (ns.binderName p.id).toString), ("callee", toJson c.toString)]
  let recInfo := if calls.isEmpty then recInfo else ("recursiveCalls", Json.arr calls) :: recInfo
  return (Json.mkObj ([
    ("id", toJson (ns.id g)), ("event", toJson e.id),
    ("case", toJson (caseLabel d)),
    ("locals", Json.arr ((locals d).map (binder ns))), ("target", encoded ty),
    ("children", toJson (pending.map ns.id)), ("inherited", toJson shared),
    ("assignment", encoded (ns.term raw)), ("lifted", encoded closed), ("obligations", Json.arr obligations),
    ("inlined", toJson (pieces.map fun p => ns.id p.1)),
    ("liftedType", encoded liftedType), ("parameters", toJson (order.map ns.id)),
    ("dependencies", toJson fixed), ("recursive", toJson e.recursor?.isSome),
    ("recursivePremises", toJson (e.premises.map fun p => (ns.binderName p.id).toString))
  ] ++ recInfo), pending)

/-- For a proof such as `⟨by t, by u⟩` the entry point is the surrounding
    expression recorded by the elaborator. It still has the actual holes,
    including delayed abstractions under lambdas and match alternatives.
    Never take a completed declaration for the outer assignment. -/
private def withTermFrame (group : Array Event) (key? : Option Nat := none) : Array Event := Id.run do
  let some outer := group.find? (fun e => e.info.stx.getKind == `Lean.Parser.Term.byTactic) |
    return group
  let some frame := outer.frame? | return group
  let some type := frame.info.expectedType? | return group
  if frame.info.expr.consumeMData.isMVar then return group
  let some g := outer.info.goalsBefore.head? | return group
  let some d := outer.info.mctxBefore.findDecl? g | return group
  let root : MVarId := ⟨key?.map (Name.num `_leanLinkTermContext) |>.getD `_leanLinkTermContext⟩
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
    id := key?.getD ((group.back?.map (·.id + 1)).getD 0)
    info := tactic, ctx := frame.ctx, isFrame := true, frame? := none }
  return group.push event

/- Collect the calls in the assignment at this goal, stopping before
   any argument that is itself another open obligation. A premise may
   depend on hypotheses introduced since entering the branch. -/
private def callsAt (steps : Steps) (goal : MVarId) (branch : MetavarDecl) (self : FVarId)
    (callee? : Option Name := none) :
    IO (Array RecPremise) := do
  let (e, d) ← IO.ofExcept (getGoal steps goal)
  let (pending, context) := frontierWithContext steps e goal
  let children ← pending.mapM fun id => do
    return (id, (← IO.ofExcept (getGoal steps id)).2)
  let m := (liftChildren context d children false).1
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
    let key := Name.str goal.name "_recPremise"
    let key := callee?.map (fun c => key ++ c) |>.getD key
    let id : FVarId := ⟨.num key result.size⟩
    let domain := closeLocals e m extra (resolve e ty) false
    let argument := closeLocals e m extra call.headBeta.consumeMData true
    let replacement := mkAppN (mkFVar id) (arguments extra)
    result := result.push { id, domain, argument, pattern := call, replacement, callee? }
    v := refactor v call replacement
  return result

/-- Only inline definitions produced in the private environment for the
    branch-parameterized recursion rule. Never unfold an existing theorem. -/
private partial def expandRule (base generated : Environment) (term : Expr)
    (active : List Name := []) (retain : ConstantInfo → Bool := fun _ => false) : Except String Expr := do
  let mut result := term
  for c in term.getUsedConstants do
    if base.contains c then continue
    if active.contains c then throw s!"recursive auxiliary declaration {c}"
    let some info := generated.find? c | throw s!"unknown auxiliary declaration {c}"
    if retain info then continue
    let some value := info.value? true | throw s!"opaque auxiliary declaration {c}"
    let value ← expandRule base generated value (c :: active) retain
    result := result.replace fun
      | .const n levels => if n == c then some (value.instantiateLevelParams info.levelParams levels) else none
      | _ => none
  return result

/-- Use the local variable's identity to distinguish declarations in a
    mutual block, including clauses that prove the same proposition. -/
private structure Member where
  name : Name
  self : FVarId
  root : MVarId
  branches : Array MVarId

/-- Give the recursion compiler just the structural context, with the
    tactic blocks as parameters. Every member has the same telescope of
    proof parameters, even for calls to other members of the group. -/
private def branchDefinition (env : Environment) (levels : List Name) (steps : Steps)
    (member : Member) (family : Array Member) (targets : Array MVarId) : IO PreDefinition := do
  let root := member.root
  let (e, d) ← IO.ofExcept (getGoal steps root)
  let original := member.name
  let self := member.self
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
  let functions := family.map fun other =>
    mkAppN (mkConst (other.name ++ `_leanLinkBranchRule) (levels.map mkLevelParam)) (placeholders ++ sectionVars)
  let assignment := resolve e (instantiate m (mkMVar root))
  let replaced := assignment.replaceFVars (family.map fun other => mkFVar other.self) functions
  let mut value := close e m d replaced true
  let mut type := closedType e m d
  for (id, domain) in params.reverse do
    let hole := mkFVar ⟨id.name⟩
    if member.branches.contains id && !value.containsFVar ⟨id.name⟩ then throw (IO.userError "unused recursion premise")
    value := mkLambda id.name .default domain (value.abstract #[hole])
    type := mkForall id.name .default domain type
  IO.ofExcept (requireClosed root "recursive context" value)
  IO.ofExcept (requireClosed root "recursion rule type" type)
  return {
    ref := e.info.stx, kind := .theorem, levelParams := levels, modifiers := {}
    declName := name, binders := .missing, type, value, termination := TerminationHints.none }

private def recursionRule (env : Environment) (levels : List Name) (steps : Steps)
    (root : MVarId) (family : Array Member) (targets : Array MVarId) : IO Expr := do
  let (e, _) ← IO.ofExcept (getGoal steps root)
  let some original := e.ctx.parentDecl? | throw (IO.userError "missing recursive declaration")
  let name := original ++ `_leanLinkBranchRule
  let predefs ← family.mapM fun other => branchDefinition env levels steps other family targets
  let ctx := { e.ctx with env, options := Elab.async.set e.ctx.options false }
  let generated ← ctx.runMetaM {} do
    Term.TermElabM.run' (addPreDefinitions ({}, #[]) predefs)
    let messages ← Core.getMessageLog
    if messages.hasErrors then
      let errors ← messages.toList.mapM fun message => message.toString
      throwError "{String.intercalate "\n" errors}"
    getEnv
  let some rule := generated.find? name | throw (IO.userError "no recursion rule produced")
  let some proof := rule.value? true | throw (IO.userError "no compiled recursion rule")
  let result ← IO.ofExcept (expandRule env generated proof)
  IO.ofExcept (requireClosed root "compiled recursion rule" result)
  if family.any (fun m => result.getUsedConstants.contains m.name) then throw (IO.userError "circular recursion rule")
  return result

private def prepareRecursion (env : Environment) (levels : List Name)
    (entry : Event) (root : MVarId) (original : Steps) (family : Array Member) : IO (Event × Steps) := do
  let branches := family.flatMap (·.branches)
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
      for member in family do
        let target := if family.size == 1 then none else some member.name
        for call in (← callsAt original id base member.self target) do calls := calls.push (id, call)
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
  let compiled ← recursionRule env levels steps root family branches
  let event := if family.size == 1 then { entry with recursor? := some compiled } else
    { entry with
      recursor? := some compiled
      mutualNames := family.map (·.name)
      info := { entry.info with goalsAfter := branches.toList } }
  return (event, steps.insert root event)

private def namesLocal (l : LocalDecl) (n : Name) : Bool :=
  let user := l.userName.eraseMacroScopes.toString
  let full := n.eraseMacroScopes.toString
  full == user || full.endsWith ("." ++ user)

/-- A direct by-block can call the theorem recursively in a branch of
    cases. Keep preceding introductions as separate assignments. Use the
    first split itself as the recursion compiler's structural context. -/
private def directBranch? (group : Array Event) (steps : Steps) : Option Event := Id.run do
  let some outer := group.find? (fun e => e.info.stx.getKind == `Lean.Parser.Term.byTactic) |
    return none
  let some first := outer.info.goalsBefore.head? | return none
  let mut goal := first
  let mut seen : Std.HashSet MVarId := {}
  while !seen.contains goal do
    seen := seen.insert goal
    let some e := steps[goal]? | return none
    if e.info.goalsBefore.head? != some goal then return none
    let some d := e.info.mctxBefore.findDecl? goal | return none
    if !d.lctx.any (·.isAuxDecl) then return none
    let next := frontier steps e goal
    if next.size > 1 then return some e
    let #[g] := next | return none
    goal := g
  return none

/-- Re-elaborate a family of recursive proofs as a single rule. The root
    for the requested theorem depends on every member's branch assignments.
    The local function variable, never a comparison of theorem types,
    determines the callee. Each member keeps its own source events. -/
private def prepareProof (env : Environment) (levels : List Name) (name : Name)
    (entries own : Array Event) : IO (Array Event × Steps) := do
  let initial := stepIndex own
  let some frame := own.find? (·.isFrame) <|> directBranch? own initial | return (own, initial)
  let some root := frame.info.goalsBefore.head? | return (own, initial)
  let (_, d) ← IO.ofExcept (getGoal initial root)
  let full := focusTerm frame root
  let aux := d.lctx.foldl (fun (ls : Array LocalDecl) l =>
    if l.isAuxDecl then ls.push l else ls) #[]
  if !aux.any (fun l => full.containsFVar l.fvarId) then return (own, initial)
  if let #[decl] := aux then
    unless namesLocal decl name do throw (IO.userError "the recursive variable belongs to another declaration")
    let member : Member := { name, self := decl.fvarId, root, branches := frontier initial frame root }
    let (_, steps) ← prepareRecursion env levels frame root initial #[member]
    return (own, steps)
  let names := (entries.filterMap (·.ctx.parentDecl?)).toList.eraseDups.toArray
  let mut members := #[]
  let mut allSteps : Steps := {}
  let mut selected := none
  for l in aux do
    let #[n] := names.filter (namesLocal l) |
      throw (IO.userError s!"{l.userName}: missing or ambiguous recursive declaration")
    let some (.thmInfo info) := env.find? n | throw (IO.userError s!"{n}: expected a theorem")
    unless levels == info.levelParams do throw (IO.userError "joint recursion needs aligned universes")
    let group := withTermFrame (entries.filter (·.ctx.parentDecl? == some n)) (some (entries.size + members.size))
    let part := stepIndex group
    let some outer := group.find? (·.isFrame) <|> directBranch? group part | throw (IO.userError s!"{n}: missing the recursive frame")
    let some key := outer.info.goalsBefore.head? | throw (IO.userError s!"{n}: no branch root")
    let (_, base) ← IO.ofExcept (getGoal part key)
    unless aux.all (fun a => base.lctx.contains a.fvarId) do
      throw (IO.userError s!"{n}: different recursion context")
    for (id, e) in part do
      if allSteps.contains id then throw (IO.userError s!"{n}: duplicate goal in mutual clauses")
      allSteps := allSteps.insert id e
    let member : Member := { name := n, self := l.fvarId, root := key, branches := frontier part outer key }
    members := members.push member
    if n == name then selected := some (outer, key)
  let some (entry, id) := selected | throw (IO.userError s!"{name}: not part of this recursion")
  let (event, steps) ← prepareRecursion env levels entry id allSteps members
  let group := entries.filter fun e => members.any fun m => e.ctx.parentDecl? == some m.name
  return (if event.isFrame then group.push event else group.map fun e => if e.id == event.id then event else e, steps)

-- Recover the levels of lifted let-rec placeholders from their checked
-- signatures. No theorem value is consulted. The final declaration and
-- all of its local functions share the mutual block's level parameters.
private def withLocalLevels (env : Environment) (owner : Name) (steps : Steps) : Steps := Id.run do
  let mut levels : Std.HashMap Name (List Level) := {}
  for (g, e) in steps do
    let some d := e.info.mctxBefore.findDecl? g | continue
    for (_, n) in d.lctx.auxDeclToFullName.toList do
      if n == owner || !owner.isPrefixOf n || levels.contains n then continue
      let some info := env.find? n | continue
      if !info.levelParams.isEmpty then
        levels := levels.insert n (info.levelParams.map mkLevelParam)
  if levels.isEmpty then return steps
  return steps.map fun _ e => { e with localLevels := levels }

/-- Follow the assignment graph from the goal that Lean started for this by-block. -/
private def plan (ns : RecordNames) (entries : Array Event) (steps : Steps) : Except String (MVarId × Array Json) := do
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
    let (step, children) ← proofStep ns steps inlined g
    result := result.push step
    todo := todo ++ children.reverse
  if outer.isFrame then
    if outer.info.goalsAfter.isEmpty || !outer.info.goalsAfter.all seen.contains then
      throw "a surrounding expression did not preserve all of its tactic holes"
  return (root, result)

-- A tactic in the type of the declaration (e.g. the bound of a Fin
-- index) elaborates the statement, not the proof. Keep those events
-- separate even when Lean gives them the very same parentDecl name.
-- Stop at the value, so signatures inside the proof stay in the proof.
private partial def signatureRanges (stx : Syntax) : Array Syntax.Range := Id.run do
  if stx.isOfKind `Lean.Parser.Command.declSig ||
      stx.isOfKind `Lean.Parser.Command.optDeclSig then
    return stx.getRange?.toArray
  if stx.isOfKind `Lean.Parser.Command.declValSimple ||
      stx.isOfKind `Lean.Parser.Command.declValEqns ||
      stx.isOfKind `Lean.Parser.Command.whereStructInst then return #[]
  return stx.getArgs.flatMap signatureRanges

private def separateSignature (command : Syntax) (entries : Array Event) :
    Array Event × Array Event := Id.run do
  let ranges := signatureRanges command
  if ranges.isEmpty then return (entries, #[])
  let mut inType : Std.HashSet Nat := {}
  for e in entries do
    if let some parent := e.parent then
      if inType.contains parent then inType := inType.insert e.id
    else if let some r := e.info.stx.getRange? then
      if ranges.any fun s => s.start <= r.start && r.stop <= s.stop then
        inType := inType.insert e.id
  if inType.isEmpty then return (entries, #[])
  return entries.partition (fun e => !inType.contains e.id)

def write (out : IO.FS.Handle) (env : Environment) (entries : Array Event)
    (command : Syntax) (names : Array String) (evidence : RecordNames → Event → IO Json := fun _ _ => pure .null) : IO Nat := do
  let (entries, signature) := separateSignature command (committedEvents entries)
  let mut count := 0
  let mut visited : Std.HashSet Name := {}
  for entry in entries do
    let some name := entry.ctx.parentDecl? | continue
    if visited.contains name then continue
    visited := visited.insert name
    if !names.isEmpty && !names.contains name.toString then continue
    let some (.thmInfo theoremInfo) := env.find? name | continue
    let own := withTermFrame (entries.filter (·.ctx.parentDecl? == some name))
    let (group, ns, prepared) ← try
        let (group, steps) ← prepareProof env theoremInfo.levelParams name entries own
        let ns := recordNames group
        pure (group, ns, plan ns group (withLocalLevels env name steps))
      catch err => pure (own, recordNames own, .error err.toString)
    let details ← group.filterMapM fun event => do
      let value ← evidence ns event
      return if value == .null then none else some (Json.mkObj [
        ("event", toJson event.id), ("simpEvidence", value)])
    let typeEvents := signature.filter (·.ctx.parentDecl? == some name)
    let header := [
      ("record", toJson "proof"), ("name", toJson name.toString), ("commandSpan", span command),
      ("type", encoded theoremInfo.type), ("universes", toJson (theoremInfo.levelParams.map Name.toString)),
      ("events", Json.arr (group.map (Event.record ns))), ("evidence", Json.arr details)
    ] ++ if typeEvents.isEmpty then [] else
      [("signatureEvents", Json.arr (typeEvents.map (Event.record (recordNames typeEvents))))]
    let body := match prepared with
      | .error msg => [("error", toJson msg)]
      | .ok (root, steps) => [("root", toJson (ns.id root)), ("steps", Json.arr steps)]
    out.putStrLn (Json.mkObj (header ++ body)).compress
    count := count + 1
  return count

/-- An isolated interactive command. Its input has a type and the number
    of preceding binders, never a proof of the requested proposition. -/
structure GoalScope where
  type : String
  locals : Array String := #[]
  hidden : Array Bool := #[]
  places : Array Nat := #[]
  keys : Array Nat := #[]
  assignable : Bool := false
  lifted : Nat := 0
  tag : String := ""
  deriving FromJson

structure GoalRequest where
  scopes : Array GoalScope
  visible : Nat
  schedule : Array Nat := #[]
  tactic : String
  levels : Array String := #[]
  deriving FromJson

private def stepTelescope (m : MetavarContext) (d : MetavarDecl) : Expr :=
  let ds := locals d
  let xs := localVars ds
  ds.size.foldRev (init := (instantiate m d.type).abstract xs) fun i h b =>
    let l := ds[i]
    let ty := (instantiate m l.type).abstractRange i xs
    if let some v := l.value? then
      mkLet l.userName ty ((instantiate m v).abstractRange i xs) b
    else mkForall l.userName l.binderInfo ty b

-- Tactic goals and TypeTheory use the kernel literal for a natural
-- number. Collapse only the exact standard Nat instance. An overloaded
-- numeral, including an alternative instance on Nat, must keep its type
-- and dictionary. This also keeps hole-containing targets comparable
-- without reducing an expression over an unassigned witness.
private def kernelNumerals (type : Expr) : Expr :=
  type.replace fun e => Id.run do
    unless e.isAppOfArity ``OfNat.ofNat 3 do return none
    let .lit (.natVal n) := e.appFn!.appArg! | return none
    if e == mkNatLit n then return some (mkRawNatLit n)
    return none

-- A single tactic may address a case other than the main goal, solve
-- several siblings, or only permute them. Keep their metavariable ids
-- until the corresponding TypeTheory actions have all been checked.
private def transition (decl : Name) (base : Environment) (root : MVarId) (parent : MetavarDecl)
    (children : Array (MVarId × MetavarDecl)) (siblings : List MVarId)
    (context : MetavarContext) : TermElabM (Json × Array (MVarId × Expr) × Bool) := do
  let (masked, shared) := liftChildren context parent children true
  let markers := children.map fun (g, _) => mkFVar ⟨g.name⟩
  let holes := children.map fun (g, _) => mkMVar g
  let generated ← getEnv
  let finish := fun v xs => do
    let result ← match expandRule base generated v [] (LeanLink.nativeAssumption decl) with
      | .ok expr => pure expr
      | .error msg => throwError "unsupported local declaration in the tactic proof: {msg}"
    -- replaceFVars abstracts and then instantiates its arguments. It
    -- must run before the surrounding hypotheses become loose indices.
    let result := (result.replaceFVars markers holes).abstract xs
    if result.hasFVar || result.hasLevelMVar || result.hasSorry ||
        (result.collectMVars {}).result.any (fun id => !holes.contains (mkMVar id) && !siblings.contains id) then
      throwError "unresolved variable or admission in tactic output"
    return result
  let assignment ← finish (instantiate masked (mkMVar root)) (localVars (locals parent))
  let targets ← children.mapM fun (_, d) => finish (kernelNumerals (stepTelescope masked d)) #[]
  let mut used := (assignment.collectMVars {}).result
  for _ in [:children.size] do
    let previous := used.size
    for i in [:children.size] do
      if !used.contains children[i]!.1 then continue
      for id in (targets[i]!.collectMVars {}).result do
        if !used.contains id then used := used.push id
    if previous == used.size then break
  let mut entries := #[]
  let mut seen := #[]
  for i in [:children.size] do
    let (g, d) := children[i]!
    if !used.contains g then continue
    seen := seen.push (g, targets[i]!)
    entries := entries.push <| Json.mkObj [("id", toJson g.name.toString),
      ("case", toJson (caseLabel d)),
      ("locals", Json.arr ((locals d).map (binder {}))), ("target", encoded targets[i]!),
      ("hidden", toJson ((locals d).map fun decl => decl.userName.hasMacroScopes)),
      ("inherited", toJson shared[i]!)]
  let retained := (targets.push assignment).any fun t =>
    t.getUsedConstants.any fun n => !base.contains n
  return (Json.mkObj [("id", toJson root.name.toString), ("assignment", encoded assignment),
    ("goals", Json.arr entries)], seen, retained)

-- Reuse the same free-variable identity in sibling contexts, even when
-- names shadow. Binder positions in this closed telescope either name an
-- already created witness or introduce a genuine local (including a let).
private def openScope (scope : GoalScope) (domain : Expr) (known : Std.HashMap Nat MVarId)
    (shared : Std.HashMap Nat FVarId) : TermElabM (MVarId × MVarId × Std.HashMap Nat FVarId) := do
  let mut t := domain
  let mut context : LocalContext := {}
  let mut localIds := shared
  let mut i := 0
  if scope.keys.size + scope.lifted != scope.locals.size || scope.locals.size != scope.hidden.size then
    throwError "incorrect number of local ids"
  for place in scope.places do
    t := t.consumeMData
    if place > 0 then
      let some g := known[place]? | throwError "missing witness"
      let .forallE _ _ b _ := t | throwError "expected a witness binder"
      t := b.instantiate1 (mkMVar g)
      continue
    let some key := scope.keys[i]? | throwError "unexpected local"
    let x ← match localIds[key]? with
      | some x => pure x
      | none => mkFreshFVarId
    localIds := localIds.insert key x
    let name := scope.locals[i]!.toName
    let userName ← if scope.hidden[i]! then mkFreshUserName name else pure name
    match t with
    | .forallE _ ty b bi =>
      context := context.mkLocalDecl x userName ty bi
      t := b.instantiate1 (mkFVar x)
    | .letE _ ty v b _ =>
      context := context.mkLetDecl x userName ty v
      t := b.instantiate1 (mkFVar x)
    | _ => throwError "expected a local binder"
    i := i+1
  unless i == scope.keys.size do throwError "incomplete local telescope"
  let kind := if scope.assignable then MetavarKind.natural else .syntheticOpaque
  let decls := context.foldl (fun ds d => ds.push d) (#[] : Array LocalDecl)
  let goal ← Meta.withExistingLocalDecls decls.toList <| Meta.mkFreshExprMVar (some t) kind
  let mut names := #[]
  for j in [i:scope.locals.size] do
    let n := scope.locals[j]!.toName
    names := names.push (← if scope.hidden[j]! then mkFreshUserName n else pure n)
  let (_, inner) ← goal.mvarId!.introN scope.lifted names.toList
  return (inner, goal.mvarId!, localIds)

-- A dependent premise sees the witness as a function. Its interactive
-- proof goal lives under that function's binders. Before instantiating
-- postponed substitutions, give the still open function the same wire
-- id as its body. The real metavariable context is never modified.
private def wireHoles (m : MetavarContext) (lifted : Array (MVarId × MVarId))
    (pending : Array MVarId) : MetavarContext := Id.run do
  let mut m := m
  for (outer, inner) in lifted do
    if pending.contains inner then
      m := { m with eAssignment := m.eAssignment.insert outer (mkMVar inner), dAssignment := m.dAssignment.erase outer }
  return m

private def stepSnapshot (m : MetavarContext) (roots : Array MVarId)
    (suspended : Array MVarId) (fresh : Std.HashMap MVarId Expr := {}) : TermElabM Json := do
  let mut entries := #[]
  for root in roots do
    let parent ← root.getDecl
    let expected := fresh[root]?.getD (kernelNumerals (stepTelescope m parent))
    if expected.hasFVar || expected.hasLooseBVars || expected.hasLevelMVar || expected.hasSorry ||
        (expected.collectMVars {}).result.any (fun id => !roots.contains id && !suspended.contains id) then
      throwError "unbound variable in open goal"
    entries := entries.push <| Json.mkObj [("id", toJson root.name.toString), ("target", encoded expected)]
  return Json.arr entries

-- The closed telescope is printed with raw numeric literals so an
-- already elaborated OfNat argument does not gain a wrapper every time
-- the goal is reopened. Arithmetic tactics expect ordinary surface
-- numerals at value positions, including in a freshly supplied goal.
private def surfaceNumerals (type : Expr) : Expr :=
  type.replace fun e =>
    if e.isAppOf ``OfNat.ofNat || e.isAppOf ``instOfNatNat then some e
    else match e with
      | .lit (.natVal n) => some (mkNatLit n)
      | _ => none

-- Encode the checked changes to a list of goals. Both a new interactive
-- call and an existing LeanState use the same assignment and scope checks.
private def encodeStep (decl : Name) (base : Environment)
    (roots : Array MVarId) (parents : Array MetavarDecl) (initial : Json)
    (lifted : Array (MVarId × MVarId)) (held : Array (MVarId × Nat))
    (schedule : Array Nat) (recordIdle : Bool) (goals : List MVarId)
    (saved : Bool := false) :
    TermElabM (Json × Option Environment) := do
  let some first := roots[0]? | throwError "no open goal"
  let mut suspended := held.map fun (id, p) => (id, toJson p)
  let pending ← goals.filterM fun g => return !(← g.isAssigned)
  for (g, _) in suspended do
    if (← g.isAssigned) || pending.contains g then throwError "an unfinished witness was reassigned"
  let m ← getMCtx
  let mut wire := wireHoles m lifted pending.toArray
  for (outer, inner) in lifted do
    if pending.contains inner then continue
    let incomplete := (instantiate m (mkMVar inner)).hasExprMVar
    if incomplete then
      -- This step created a new goal inside a lifted hole. Preserve
      -- the outer reference in its siblings until the last child closes.
      wire := { wire with eAssignment := wire.eAssignment.erase outer, dAssignment := wire.dAssignment.erase outer }
    if incomplete || !roots.contains inner then
      -- A previous saved step can have assigned the body to a term
      -- with holes. Its original id, unlike its position, survives.
      let key := if saved then toJson inner.name.toString else toJson (roots.idxOf inner + 1)
      suspended := suspended.push (outer, key)
  let mut fresh : Std.HashMap MVarId Expr := {}
  let siblings := pending.filter (roots.contains ·) ++ (suspended.map Prod.fst).toList
  let children ← (pending.filter fun g => !roots.contains g).toArray.mapM fun g => return (g, ← g.getDecl)
  if pending.eraseDups.length != pending.length then throwError "duplicate subgoal"
  let mut steps := #[]
  let mut retained := false
  for position in schedule do
    if position > roots.size then continue
    let root := roots[position-1]!
    if pending.contains root then continue
    unless ← root.isAssigned do throwError "a goal disappeared without an assignment"
    let (row, entries, used) ← transition decl base root parents[position-1]! children siblings wire
    retained := retained || used
    steps := steps.push row
    for (id, value) in entries do fresh := fresh.insert id value
  if steps.isEmpty && recordIdle then
    let (row, _, used) ← transition decl base first parents[0]! #[(first, ← first.getDecl)] (siblings.erase first) wire
    retained := retained || used
    steps := steps.push row
  let final ← stepSnapshot wire pending.toArray (suspended.map Prod.fst) fresh
  let refs := suspended.map fun (id, p) =>
    Json.mkObj [("id", toJson id.name.toString), ("position", p)]
  let value := Json.mkObj [("before", initial), ("final", final), ("steps", Json.arr steps),
    ("suspended", Json.arr refs), ("after", toJson (ids pending))]
  let generated ← getEnv
  return (value, if retained then some generated else none)

-- Read the two saved metavariable contexts. In particular we do not
-- parse or execute the recorded tactic, or inspect the theorem value.
private def savedStep (base : Environment) (prev next : ProofState) :
    TermElabM (Json × Option Environment) := do
  let before := prev.metaState.mctx
  let roots := prev.goals.toArray
  let parents ← roots.mapM fun g => do
    let some d := before.decls.find? g | throwError "missing saved goal"
    pure d
  -- A postponed substitution under binders is an application of an
  -- outer function to its locals. Refine records its body as the goal.
  -- Match the two using Lean's delayed assignment, never display names.
  let mut lifted := #[]
  let mut hidden := #[]
  for d in parents do
    for id in ((stepTelescope before d).collectMVars {}).result do
      if roots.contains id || lifted.any (·.1 == id) then continue
      let some a := before.getDelayedMVarAssignmentCore? id
        | throwError "unbound variable in saved goal"
      lifted := lifted.push (id, a.mvarIdPending)
      unless roots.contains a.mvarIdPending do hidden := hidden.push id
  let wire := wireHoles before lifted roots
  let initial ← stepSnapshot wire roots hidden
  -- A dependent goal can precede its witness. If a single command
  -- assigned both, check the witness first and keep the final order.
  let deps := parents.map fun d => ((stepTelescope wire d).collectMVars {}).result
  let mut order : Array Nat := #[]
  for _ in [:roots.size] do
    let some i := (Array.range roots.size).find? fun i =>
        !order.contains (i+1) && deps[i]!.all (fun id => hidden.contains id || order.contains (roots.idxOf id + 1))
      | throwError "a goal depends on a missing or cyclic witness"
    order := order.push (i+1)
  let decl := Name.str `LeanLinkState ("step" ++ toString next.parent)
  encodeStep decl base roots parents initial lifted #[] order
    (deps.all (·.isEmpty)) next.goals (saved := true)

def savedTransition (base : Environment) (prev next : ProofState) :
    IO (Json × Option Environment) := do
  let ctx : Core.Context := {
    fileName := "<LeanState>", fileMap := FileMap.ofString ""
    options := Elab.async.set {} false
  }
  let action := savedStep base prev next
  let result ← ((action.run' |>.run' (s := next.metaState)).run ctx next.coreState).toIO'
  match result with
  | .error e => throw (IO.userError (← e.toMessageData.toString))
  | .ok (value, _) => return value

-- Only the assignments, their open holes and their typed local contexts
-- leave this fresh elaboration state. No declaration of the target exists.
def runGoal (decl : Name) (r : GoalRequest) (types : Array Syntax) (tac : Syntax) : TermElabM (Json × Option Environment) := do
  let base ← getEnv
  Term.withDeclName decl <| Term.withoutErrToSorry <| Term.withLevelNames (r.levels.toList.map String.toName) do
    let positions := (Array.range r.scopes.size).map (·+1)
    let schedule := if r.schedule.isEmpty then positions else r.schedule
    unless schedule.size == positions.size && positions.all (schedule.contains ·) do
      throwError "invalid goal order"
    let mut known : Std.HashMap Nat MVarId := {}
    let mut witnesses : Std.HashMap Nat MVarId := {}
    let mut lifted := #[]
    let mut shared : Std.HashMap Nat FVarId := {}
    for position in schedule do
      let some scope := r.scopes[position - 1]? | throwError "invalid goal"
      let some ty := types[position - 1]? | throwError "missing goal type"
      let type ← Term.elabType ty
      Term.synthesizeSyntheticMVarsNoPostponing
      let type := surfaceNumerals (← instantiateMVars type)
      let (root, witness, nextShared) ← if !r.schedule.isEmpty then
          openScope scope type witnesses shared
        else do
          let first ← Meta.mkFreshExprMVar (some type) .syntheticOpaque
          if scope.hidden.size != scope.locals.size then throwError "incorrect number of binder names"
          let mut names := #[]
          for name in scope.locals, hidden in scope.hidden do
            let n := name.toName
            names := names.push (← if hidden then mkFreshUserName n else pure n)
          let (_, g) ← first.mvarId!.introN names.size names.toList
          pure (g, g, shared)
      shared := nextShared
      witnesses := witnesses.insert position witness
      if witness != root then lifted := lifted.push (witness, root)
      if !scope.tag.isEmpty then root.setTag (WXF.nameOfString scope.tag).eraseMacroScopes
      known := known.insert position root
    -- A witness can have a partially constructed body. TypeTheory does
    -- not unfold the witness in other goals until its body is finished.
    -- Keep it opaque here too, outside the tactic's list of open goals.
    if r.visible > positions.size then throwError "incorrect number of visible goals"
    let roots := (positions.take r.visible).map fun p => known[p]!
    let suspended := (positions.extract r.visible positions.size).map fun p => (known[p]!, p)
    let some first := roots[0]? | throwError "no open goal"
    let parents ← roots.mapM fun g => g.getDecl
    let initial ← stepSnapshot (wireHoles (← getMCtx) lifted roots) roots (suspended.map Prod.fst)
    unless tac.isOfKind `Lean.Parser.Term.byTactic do throwError "expected a tactic sequence"
    let goals ← Tactic.run first do
      Tactic.setGoals roots.toList
      Tactic.evalTactic tac[1]
    Term.synthesizeSyntheticMVarsNoPostponing
    finishTacticLocals goals
    encodeStep decl base roots parents initial lifted suspended schedule r.schedule.isEmpty goals

end LeanLink.TacticProof
