import Lean
import LeanLink.WXF
import LeanLink.TacticProof
import LeanLink.EnvStore

open Lean Elab

namespace LeanLink.TacticTrace

private def hexDigit (n : UInt8) : UInt8 :=
  if n < 10 then 48 + n else 87 + n

private def wxfHex (expr : Expr) : String := Id.run do
  let bytes := WXF.serialize (WXF.exprToSharedWXF expr)
  let mut result := ByteArray.emptyWithCapacity (2 * bytes.size)
  for byte in bytes do
    result := (result.push (hexDigit (byte / 16))).push (hexDigit (byte % 16))
  return String.fromUTF8! result

private def binderKind : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instanceImplicit"

private def goalExpressionFields (key : String) (term : Option Expr) (typed : Bool) : MetaM (List (String × Json)) := do
  let term ← term.mapM instantiateMVars
  let rendered ← term.mapM fun expr => do return (← Meta.ppExpr expr).pretty
  let fields := [(key, toJson rendered)]
  if typed then return fields ++ [(key ++ "WXFHex", toJson (term.map wxfHex))]
  return fields

private def localRecord (decl : LocalDecl) (instances : LocalInstances) (typed : Bool) : MetaM Json := do
  let type ← goalExpressionFields "type" (some decl.type) typed
  let value ← goalExpressionFields "value" decl.value? typed
  return Json.mkObj ([
    ("id", toJson decl.fvarId.name.toString),
    ("name", toJson decl.userName.toString),
    ("binderInfo", toJson (binderKind decl.binderInfo)),
    ("instanceClass", toJson ((instances.find? (fun i => i.fvar.isFVarOf decl.fvarId)).map (·.className.toString)))
  ] ++ type ++ value)

private def goalRecords (ctx : ContextInfo) (mctx : MetavarContext) (goals : List MVarId)
    (includeWXF : MVarId → Bool := fun _ => false) : IO (List Json) := do
  if goals.isEmpty then return []
  { ctx with mctx }.runMetaM {} do
    goals.mapM fun goal => do
      let some decl := mctx.findDecl? goal |
        return Json.mkObj [("id", toJson goal.name.toString), ("target", .null), ("locals", .null), ("tag", .null)]
      -- Keep the local IDs and bindings; sanitize display names as Lean's goal printer does.
      let lctx := Id.run (decl.lctx.sanitizeNames.run' { options := (← getOptions) })
      Meta.withLCtx lctx decl.localInstances do
        let typed := includeWXF goal
        let mut locals := #[]
        for localDecl in lctx do
          locals := locals.push (← localRecord localDecl decl.localInstances typed)
        let target ← goalExpressionFields "target" (some decl.type) typed
        return Json.mkObj ([
          ("id", toJson goal.name.toString),
          ("tag", toJson (if decl.userName.isAnonymous then none else some decl.userName.toString)),
          ("locals", toJson locals)
        ] ++ target)

private def spanRecord (stx : Syntax) : Json :=
  match stx.getRange? with
  | none => .null
  | some span => Json.mkObj [
      ("startByte", toJson span.start.byteIdx), ("endByte", toJson span.stop.byteIdx)
    ]

private def sourceRecord (source : String) (stx : Syntax) : Json × String :=
  match stx.getRange?, stx.getHeadInfo, stx.getTailInfo with
  | some span, .original .., .original .. =>
    (toJson (String.Pos.Raw.extract source span.start span.stop), "original")
  | some _, _, _ => (.null, if (stx.getRange? (canonicalOnly := true)).isSome then "canonicalSynthetic" else "synthetic")
  | none, _, _ => (.null, "missing")

private def assignmentRecords (mctx : MetavarContext) (before : List MVarId) : List Json :=
  before.map fun goal =>
    let (kind, pending) :=
      match mctx.getExprAssignmentCore? goal with
      | some term => ("expression", (term.collectMVars {}).result.map (fun id : MVarId => id.name.toString))
      | none => match mctx.getDelayedMVarAssignmentCore? goal with
        | some delayed => ("delayed", #[delayed.mvarIdPending.name.toString])
        | none => ("unassigned", #[])
    Json.mkObj [("goal", toJson goal.name.toString), ("kind", toJson kind), ("metavariables", toJson pending)]

/-- Lean wraps each executed rw/rewrite rule and its separator in a null node. -/
private def rewriteRule? (stx : Syntax) : Option Syntax :=
  if stx.getKind == nullKind && stx[0].getKind == `Lean.Parser.Tactic.rwRule then some stx[0] else none

private def rewriteRecord (ctx : ContextInfo) (rule? : Option Syntax) (equality : Json) : Json :=
  match rule? with
  | none => .null
  | some rule => Json.mkObj [
      ("reverse", toJson (!rule[0].isNone)), ("lemmaSpan", spanRecord rule[1]),
      ("lemmaSource", (sourceRecord ctx.fileMap.source rule[1]).1), ("equality", equality)
    ]

private def expressionFields (expr : Expr) : List (String × Json) := [
  ("wxfHex", toJson (wxfHex expr)),
  ("constants", toJson (expr.getUsedConstants.map Name.toString)),
  ("binders", toJson ((collectFVars {} expr).fvarIds.map (·.name.toString))),
  ("metavariables", toJson ((expr.collectMVars {}).result.map (·.name.toString)))
]

private def constantArguments (expr : Expr) (name : Name) (arity : Nat) : Option (Array Expr) := do
  let expr := expr.consumeMData
  let .const head _ := expr.getAppFn.consumeMData | none
  let args := expr.getAppArgs
  guard (head == name && args.size == arity)
  return args

/-- Recognize a goal rewrite through congrArg with a recorded continuation. Unwrap the symmetry
    introduced by a reverse rule so the equality follows the source lemma's orientation. -/
private def rewriteEquality (expr : Expr) (reverse : Bool) (after : List MVarId) : Option Expr := do
  let transport ← constantArguments expr `Eq.mpr 4
  let .mvar premise := transport[3]!.consumeMData | none
  guard (after.contains premise)
  let proof := transport[2]!
  let bridge := (constantArguments proof `id 2).map (·[1]!) |>.getD proof
  let congruence ← constantArguments bridge `congrArg 6
  let equality := congruence[5]!
  if reverse then
    let symmetry ← constantArguments equality `Eq.symm 4
    return symmetry[3]!
  else
    return equality

private def isSimplification (kind : Name) : Bool :=
  kind == `Lean.Parser.Tactic.simp || kind == `Lean.Parser.Tactic.simpAll ||
    kind == `Lean.Parser.Tactic.simpa || kind == `Lean.Parser.Tactic.simpaUsingBang

/-- Record the relation proof actually used for a cast or a closure by True. -/
private def simplificationTransport (expr : Expr) : Option (Name × Expr × Option MVarId) := do
  let expr := expr.consumeMData
  match expr.getAppFn.consumeMData with
  | .const head _ =>
    if head == `of_eq_true then
      let args ← constantArguments expr head 2
      return (head, args[1]!, none)
    guard (head == `Eq.mpr || head == `Eq.mp)
    let args ← constantArguments expr head 4
    let continuation := match args[3]!.consumeMData with
      | .mvar id => some id
      | _ => none
    return (head, args[2]!, continuation)
  | .mvar id =>
    let arguments := expr.getAppArgs
    guard (arguments.size == 1)
    let cast ← constantArguments arguments[0]! `Eq.mp 4
    return (`Eq.mp, cast[2]!, some id)
  | _ => none

/-- Inspect the proof's composition without inferring which rules the simplifier tried. Preserve
    applications with other heads, including congruences whose proofs bind local variables. -/
private def relationProofChildren (head : Name) (args : Array Expr) : Array Expr :=
  match head, args.size with
  | `Eq.trans, 6 => #[args[4]!, args[5]!]
  | `Iff.trans, 5 => #[args[3]!, args[4]!]
  | `congr, 8 => #[args[6]!, args[7]!]
  | `congrArg, 6 => #[args[5]!]
  | `congrFun, 6 | `congrFun', 6 => #[args[4]!]
  | `Eq.symm, 4 => #[args[3]!]
  | `propext, 3 | `Iff.symm, 3 => #[args[2]!]
  | `id, 2 => #[args[1]!]
  | _, _ => #[]

private def simplificationEvidence (ns : TacticProof.RecordNames) (expr : Expr) (after : List MVarId) : MetaM (Json × Option MVarId) := do
  let some (transport, proof, pendingGoal) := simplificationTransport expr | return (.null, none)
  -- The goal after simplifying a local hypothesis may be behind delayed assignments.
  let continuation ← match pendingGoal with
    | none => pure none
    | some id => do
      let linked ← Meta.getMVars (.mvar id)
      pure <| match after.filter linked.contains with
        | [goal] => some goal
        | _ => none
  let mut pending := #[proof]
  let mut seen : Std.HashSet Expr := {}
  let mut leaves := #[]
  while let some node := pending.back? do
    pending := pending.pop
    let node := node.consumeMData
    if seen.contains node then continue
    seen := seen.insert node
    let args := node.getAppArgs
    let head := node.getAppFn.consumeMData
    let children := match head with
      | .const name _ => relationProofChildren name args
      | _ => #[]
    if !children.isEmpty then
      pending := pending ++ children.reverse
    else
      let mut proofArguments := #[]
      for i in [:args.size] do
        let arg := args[i]!
        if !arg.hasExprMVar && (← Meta.isProof arg) then
          proofArguments := proofArguments.push i
      leaves := leaves.push (Json.mkObj (("proofArguments", toJson proofArguments) :: expressionFields (ns.term node)))
  return (Json.mkObj [
    ("transport", toJson transport.toString),
    ("continuation", toJson (continuation.map fun g => (ns.goal g).toString)),
    ("proof", Json.mkObj (expressionFields (ns.term proof))),
    ("leaves", toJson leaves)
  ], continuation)

private structure BranchGoal where
  id : MVarId
  mctx : MetavarContext

private partial def immediateTactics : InfoTree → Array (TacticInfo × PersistentArray InfoTree)
  | .context _ tree => immediateTactics tree
  | .node (.ofTacticInfo info) children => #[(info, children)]
  | .node _ children => children.toArray.flatMap immediateTactics
  | .hole _ => #[]

private def isElimination (kind : Name) : Bool :=
  kind == `Lean.Parser.Tactic.induction || kind == `Lean.Parser.Tactic.cases ||
    kind == `Lean.Parser.Tactic.funInduction || kind == `Lean.Parser.Tactic.funCases

/-- Lean records open branches as after-goals. For inline alternatives the branch entry snapshots
    are nested immediately inside the separate tactic-info node for the `with` header. -/
private def branchGoals (info : TacticInfo) (children : PersistentArray InfoTree) : Option (List BranchGoal) := do
  guard (isElimination info.stx.getKind)
  if info.stx.getArgs.back?.any Syntax.isNone then
    return (info.goalsAfter.filter fun goal => !info.goalsBefore.contains goal).map fun goal => ⟨goal, info.mctxAfter⟩
  let start := info.stx[0].getAtomVal
  let (_, alts) ← (children.toArray.flatMap immediateTactics).find? fun (header, _) =>
    header.elaborator == info.elaborator && header.goalsBefore.head? == info.goalsBefore.head? &&
      header.stx.getKind == nullKind && header.stx[0].getAtomVal == start
  let branches := (alts.toArray.flatMap immediateTactics).toList.flatMap fun (alt, _) =>
    if alt.elaborator == info.elaborator && alt.stx.getKind == nullKind && alt.stx[1].getAtomVal == "=>" then
      alt.goalsBefore.map fun goal => { id := goal, mctx := alt.mctxBefore : BranchGoal }
    else []
  guard (!branches.isEmpty)
  return branches

private def branchLinks (expr : Expr) (branches : List BranchGoal) : MetaM (Option (Array Json)) := do
  let links ← (expr.collectMVars {}).result.mapM fun mvar => do
    let linked ← Meta.getMVars (.mvar mvar)
    return (mvar, branches.filter fun branch => linked.contains branch.id)
  if !branches.all (fun branch => links.any (fun (_, goals) => goals.any (·.id == branch.id))) then
    return none
  return some (links.map fun (mvar, goals) =>
    Json.mkObj [
      ("metavariable", toJson mvar.name.toString),
      ("goals", toJson (goals.map (·.id.name.toString)))
    ])

private structure ResolvedTerms where
  assignment : Json := .null
  equality : Json := .null
  simplification : Json := .null
  continuation : Option MVarId := none
  elimination : Json := .null

/-- Instantiate solved metavariables while retaining IDs for open premises. Inline branch proofs
    are left as holes so the assignment describes the elimination and its branch obligations. -/
private def resolvedTerms (ctx : ContextInfo) (info : TacticInfo) (rule? : Option Syntax)
    (branches? : Option (List BranchGoal)) (ns : TacticProof.RecordNames := {}) : IO ResolvedTerms := do
  let kind := info.stx.getKind
  let simp := isSimplification kind
  if kind != `Lean.Parser.Tactic.exact && kind != `Lean.Parser.Tactic.apply && rule?.isNone && !simp && branches?.isNone then
    return {}
  let some goal := info.goalsBefore.head? | return {}
  let some assigned := info.mctxAfter.getExprAssignmentCore? goal | return {}
  let some decl := info.mctxBefore.findDecl? goal | return {}
  let branches := branches?.getD []
  let mctx := branches.foldl (fun (mctx : MetavarContext) branch =>
    { mctx with eAssignment := mctx.eAssignment.erase branch.id, dAssignment := mctx.dAssignment.erase branch.id }
  ) info.mctxAfter
  let (expr, text, evidence, links) ← { ctx with mctx }.runMetaM decl.lctx do
    Meta.withLCtx decl.lctx decl.localInstances do
      let expr ← instantiateMVars assigned
      let evidence ← if simp then simplificationEvidence ns expr info.goalsAfter else pure (.null, none)
      let links ← if branches?.isSome then branchLinks expr branches else pure (some #[])
      return (expr, (← Meta.ppExpr expr).pretty, evidence, links)
  let some links := links | return {}
  let resolved := Json.mkObj ([("goal", toJson goal.name.toString), ("text", toJson text)] ++ expressionFields expr)
  let equality := rule?.bind fun rule => rewriteEquality expr (!rule[0].isNone) info.goalsAfter
  let elimination ← if branches?.isSome then do
    let before ← goalRecords ctx info.mctxBefore [goal] (includeWXF := fun _ => true)
    let after ← branches.mapM fun branch => goalRecords ctx branch.mctx [branch.id] (includeWXF := fun _ => true)
    pure (Json.mkObj [("before", before.head!), ("branches", toJson after.flatten), ("metavariableLinks", toJson links)])
  else pure .null
  return {
    assignment := resolved
    equality := (equality.map (Json.mkObj ∘ expressionFields)).getD .null
    simplification := evidence.1
    continuation := evidence.2
    elimination
  }

private def theoremName (env : Environment) (decl : Option Name) : Option String := do
  let name ← decl
  match env.find? name with
  | some (.thmInfo _) => some name.toString
  | _ => none

private def writeTactic (out : IO.FS.Handle) (env : Environment) (ctx : ContextInfo) (info : TacticInfo)
    (id : Nat) (parent : Option Nat) (commandSpan : Json) (children : PersistentArray InfoTree) : IO Unit := do
  let (source, origin) := sourceRecord ctx.fileMap.source info.stx
  let rule? := rewriteRule? info.stx
  let terms ← resolvedTerms ctx info rule? (branchGoals info children)
  let sourceGoal := if terms.continuation.isSome then info.goalsBefore.head? else none
  let before ← goalRecords ctx info.mctxBefore info.goalsBefore (fun goal => sourceGoal == some goal)
  let after ← goalRecords ctx info.mctxAfter info.goalsAfter (fun goal => terms.continuation == some goal)
  out.putStrLn (Json.mkObj [
    ("record", toJson "tactic"), ("id", toJson id), ("parent", toJson parent),
    ("declaration", toJson (ctx.parentDecl?.map Name.toString)),
    ("theorem", toJson (theoremName env ctx.parentDecl?)),
    ("syntaxKind", toJson info.stx.getKind.toString), ("elaborator", toJson info.elaborator.toString),
    ("span", spanRecord info.stx), ("source", source), ("syntaxOrigin", toJson origin),
    ("commandSpan", commandSpan),
    ("goalsBefore", toJson before), ("goalsAfter", toJson after),
    ("goalAssignments", toJson (assignmentRecords info.mctxAfter info.goalsBefore)),
    ("resolvedTerm", terms.assignment), ("rewriteRule", rewriteRecord ctx rule? terms.equality),
    ("simpEvidence", terms.simplification), ("elimination", terms.elimination)
  ]).compress

private partial def writeTree (out : IO.FS.Handle) (env : Environment) (nextId : IO.Ref Nat) (commandSpan : Json)
    (parent : Option Nat) (ctx : Option ContextInfo) : InfoTree → IO Unit
  | .context info tree => writeTree out env nextId commandSpan parent (info.mergeIntoOuter? ctx) tree
  | .hole _ => pure ()
  | .node info children => do
    let mut childParent := parent
    if let (.ofTacticInfo tactic, some tacticCtx) := (info, ctx) then
      let id ← nextId.modifyGet fun n => (n, n + 1)
      writeTactic out env tacticCtx tactic id parent commandSpan children
      childParent := some id
    let childCtx := info.updateContext? ctx
    for child in children do
      writeTree out env nextId commandSpan childParent childCtx child

private def failOnErrors (messages : MessageLog) : IO Unit := do
  if messages.hasErrors then
    let errors ← (messages.toList.filter (·.severity == .error)).mapM fun message => do return ← message.toString
    throw (IO.userError ("\n".intercalate errors))

private def proofEvidence (ns : TacticProof.RecordNames) (event : TacticProof.Event) : IO Json := do
  if !isSimplification event.info.stx.getKind then return .null
  return (← resolvedTerms event.ctx event.info none none ns).simplification

/-- Lean's language frontend resets its diagnostic tasks before each command.
    In a streaming elaborator the previous tasks have already been consumed.
    Carrying them forward makes the next command's linters recursively collect
    all earlier diagnostics again, even for an unrelated declaration.

    Check parser messages before elabCommandTopLevel resets them, and read
    the asynchronous diagnostics before dropping their tasks. -/
private def traceCommand (input : Parser.InputContext) (front : Frontend.State) :
    IO (Syntax × Frontend.State) := do
  let state := front.commandState
  let scope := state.scopes.head!
  let context : Parser.ParserModuleContext := {
    env := state.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (cmd, parserState, messages) := Parser.parseCommand input context front.parserState {}
  failOnErrors messages
  let commandState := { state with
    messages := {}, infoState := { enabled := true }, traceState := {}
    snapshotTasks := #[], codeQualityEntryTasks := #[] }
  let current : Frontend.State := { commandState, parserState, cmdPos := front.parserState.pos }
  let (_, next) ← ((Frontend.elabCommandAtFrontend cmd).run { inputCtx := input }).run current
  failOnErrors next.commandState.messages
  for task in next.commandState.snapshotTasks do
    for snap in task.get.getAll do
      failOnErrors snap.diagnostics.msgLog
  return (cmd, next)

/-- Elaborate the module's source with the same import header and optional Lake setup as Lean.
    Write the info from one command at a time, so completed trees do not accumulate. -/
def run (sourceFile : System.FilePath) (moduleName : Name) (out : IO.FS.Handle)
    (setup : Option ModuleSetup := none) (theorems : Option (Array String) := none) : IO Nat := do
  let source ← IO.FS.readFile sourceFile
  let input := Parser.mkInputContext source sourceFile.toString
  let (headerStx, parserState, messages) ← Parser.parseHeader input
  let header : HeaderSyntax := headerStx
  failOnErrors messages
  if let some cfg := setup then
    if cfg.name != moduleName then
      throw (IO.userError s!"setup is for {cfg.name}, expected {moduleName}")
    cfg.dynlibs.forM Lean.loadDynlib
  -- The compiler's async setting determines auxiliary theorem names (e.g. omega's).
  -- Keep the original synchronous event order for the version-one trace.
  let options := setup.map (·.options.toOptions) |>.getD {}
  let options := if theorems.isSome then Elab.async.setIfNotSet options true else Elab.async.set options false
  unsafe Lean.enableInitializersExecution
  let (env, messages) ← if !header.isModule && setup.isNone then do
    -- The regular private importer already mapped this exact list of
    -- dependencies when it loaded the subject's .olean. Reuse those
    -- pages, never the environment containing the subject's answers.
    -- Match processHeaderCore's trust level, options and diagnostics.
    let imports := header.imports
    if imports.any (·.module.isAnonymous) then
      throw (IO.userError "cannot import an anonymous module")
    let env ← withImporting do
      finalizeImport (← LeanLink.importState imports) imports options 0
        (leakEnv := false) (loadExts := true)
    let env := env.setMainModule moduleName |>.setModulePackage none
    let msgs := checkDeprecatedImports env imports options input header.startPos messages (some header) none
    pure (env, checkModuleNamePortability moduleName input header.startPos msgs)
  else
    processHeaderCore header.startPos
      ((setup.bind (·.imports?)).getD header.imports)
      (header.isModule || (setup.map (·.isModule)).getD false)
      options messages input (mainModule := moduleName)
      (package? := setup.bind (·.package?)) (plugins := (setup.map (·.plugins)).getD #[])
      (arts := (setup.map (·.importArts)).getD {}) (headerStx? := some header)
  failOnErrors messages
  out.putStrLn (Json.mkObj [
    ("record", toJson "header"), ("schema", toJson "leanlink-tactic-trace"),
    ("version", toJson (if theorems.isSome then 2 else 1 : Nat)), ("leanVersion", toJson Lean.versionString),
    ("module", toJson moduleName.toString)
  ]).compress
  let nextId ← IO.mkRef 0
  let mut frontend : Frontend.State := {
    commandState := Command.mkState env messages options,
    parserState, cmdPos := parserState.pos
  }
  repeat
    let (cmd, next) ← traceCommand input frontend
    let trace := next.commandState.infoState.substituteLazy.get
    let commandSpan := spanRecord cmd
    if let some names := theorems then
      let entries := trace.trees.foldl (fun acc t =>
        TacticProof.events acc none none (t.substitute trace.assignment)) #[]
      let n ← TacticProof.write out next.commandState.env entries cmd names proofEvidence
      nextId.modify (· + n)
    else
      for tree in trace.trees do
        writeTree out next.commandState.env nextId commandSpan none none (tree.substitute trace.assignment)
    frontend := next
    if Parser.isTerminalCommand cmd then break
  let count ← nextId.get
  out.putStrLn (Json.mkObj [("record", toJson "end"),
    (if theorems.isSome then "proofs" else "tactics", toJson count)]).compress
  return count

end LeanLink.TacticTrace
