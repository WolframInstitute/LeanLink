import Lean
import LeanLink.WXF

open Lean Elab

namespace LeanLink.TacticTrace

private def binderKind : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instanceImplicit"

private def printExpr (term : Expr) : MetaM String := do
  return (← Meta.ppExpr (← instantiateMVars term)).pretty

private def localRecord (decl : LocalDecl) (instances : LocalInstances) : MetaM Json := do
  let value ← decl.value?.mapM printExpr
  return Json.mkObj [
    ("id", toJson decl.fvarId.name.toString),
    ("name", toJson decl.userName.toString),
    ("binderInfo", toJson (binderKind decl.binderInfo)),
    ("instanceClass", toJson ((instances.find? (fun i => i.fvar.isFVarOf decl.fvarId)).map (·.className.toString))),
    ("type", toJson (← printExpr decl.type)),
    ("value", toJson value)
  ]

private def goalRecords (ctx : ContextInfo) (mctx : MetavarContext) (goals : List MVarId) : IO (List Json) := do
  if goals.isEmpty then return []
  { ctx with mctx }.runMetaM {} do
    goals.mapM fun goal => do
      let some decl := mctx.findDecl? goal |
        return Json.mkObj [("id", toJson goal.name.toString), ("target", .null), ("locals", .null), ("tag", .null)]
      -- Keep the local IDs and bindings; sanitize display names as Lean's goal printer does.
      let lctx := Id.run (decl.lctx.sanitizeNames.run' { options := (← getOptions) })
      Meta.withLCtx lctx decl.localInstances do
        let mut locals := #[]
        for localDecl in lctx do
          locals := locals.push (← localRecord localDecl decl.localInstances)
        return Json.mkObj [
          ("id", toJson goal.name.toString),
          ("tag", toJson (if decl.userName.isAnonymous then none else some decl.userName.toString)),
          ("target", toJson (← printExpr decl.type)),
          ("locals", toJson locals)
        ]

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

private def hexDigit (n : UInt8) : UInt8 :=
  if n < 10 then 48 + n else 87 + n

private def wxfHex (expr : Expr) : String := Id.run do
  let bytes := WXF.serialize (WXF.exprToSharedWXF expr)
  let mut result := ByteArray.emptyWithCapacity (2 * bytes.size)
  for byte in bytes do
    result := (result.push (hexDigit (byte / 16))).push (hexDigit (byte % 16))
  return String.fromUTF8! result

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

private def simplificationEvidence (expr : Expr) (after : List MVarId) : MetaM Json := do
  let some (transport, proof, pendingGoal) := simplificationTransport expr | return .null
  -- The goal after simplifying a local hypothesis may be behind delayed assignments.
  let continuation ← match pendingGoal with
    | none => pure none
    | some id => do
      let linked ← Meta.getMVars (.mvar id)
      pure <| match after.filter linked.contains with
        | [goal] => some goal.name.toString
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
      leaves := leaves.push (Json.mkObj (("proofArguments", toJson proofArguments) :: expressionFields node))
  return Json.mkObj [
    ("transport", toJson transport.toString),
    ("continuation", toJson continuation),
    ("proof", Json.mkObj (expressionFields proof)),
    ("leaves", toJson leaves)
  ]

/-- Instantiate solved metavariables while retaining IDs for open premises. -/
private def resolvedTerms (ctx : ContextInfo) (info : TacticInfo) (rule? : Option Syntax) : IO (Json × Json × Json) := do
  let kind := info.stx.getKind
  let simp := isSimplification kind
  if kind != `Lean.Parser.Tactic.exact && kind != `Lean.Parser.Tactic.apply && rule?.isNone && !simp then
    return (.null, .null, .null)
  let some goal := info.goalsBefore.head? | return (.null, .null, .null)
  let some assigned := info.mctxAfter.getExprAssignmentCore? goal | return (.null, .null, .null)
  let some decl := info.mctxBefore.findDecl? goal | return (.null, .null, .null)
  let (expr, text, evidence) ← { ctx with mctx := info.mctxAfter }.runMetaM decl.lctx do
    Meta.withLCtx decl.lctx decl.localInstances do
      let expr ← instantiateMVars assigned
      let evidence ← if simp then simplificationEvidence expr info.goalsAfter else pure .null
      return (expr, (← Meta.ppExpr expr).pretty, evidence)
  let resolved := Json.mkObj ([("goal", toJson goal.name.toString), ("text", toJson text)] ++ expressionFields expr)
  let equality := rule?.bind fun rule => rewriteEquality expr (!rule[0].isNone) info.goalsAfter
  return (resolved, (equality.map (Json.mkObj ∘ expressionFields)).getD .null, evidence)

private def theoremName (env : Environment) (decl : Option Name) : Option String := do
  let name ← decl
  match env.find? name with
  | some (.thmInfo _) => some name.toString
  | _ => none

private def writeTactic (out : IO.FS.Handle) (env : Environment) (ctx : ContextInfo) (info : TacticInfo)
    (id : Nat) (parent : Option Nat) (commandSpan : Json) : IO Unit := do
  let (source, origin) := sourceRecord ctx.fileMap.source info.stx
  let before ← goalRecords ctx info.mctxBefore info.goalsBefore
  let after ← goalRecords ctx info.mctxAfter info.goalsAfter
  let rule? := rewriteRule? info.stx
  let (resolved, equality, evidence) ← resolvedTerms ctx info rule?
  out.putStrLn (Json.mkObj [
    ("record", toJson "tactic"), ("id", toJson id), ("parent", toJson parent),
    ("declaration", toJson (ctx.parentDecl?.map Name.toString)),
    ("theorem", toJson (theoremName env ctx.parentDecl?)),
    ("syntaxKind", toJson info.stx.getKind.toString), ("elaborator", toJson info.elaborator.toString),
    ("span", spanRecord info.stx), ("source", source), ("syntaxOrigin", toJson origin),
    ("commandSpan", commandSpan),
    ("goalsBefore", toJson before), ("goalsAfter", toJson after),
    ("goalAssignments", toJson (assignmentRecords info.mctxAfter info.goalsBefore)),
    ("resolvedTerm", resolved), ("rewriteRule", rewriteRecord ctx rule? equality), ("simpEvidence", evidence)
  ]).compress

private partial def writeTree (out : IO.FS.Handle) (env : Environment) (nextId : IO.Ref Nat) (commandSpan : Json)
    (parent : Option Nat) (ctx : Option ContextInfo) : InfoTree → IO Unit
  | .context info tree => writeTree out env nextId commandSpan parent (info.mergeIntoOuter? ctx) tree
  | .hole _ => pure ()
  | .node info children => do
    let mut childParent := parent
    if let (.ofTacticInfo tactic, some tacticCtx) := (info, ctx) then
      let id ← nextId.modifyGet fun n => (n, n + 1)
      writeTactic out env tacticCtx tactic id parent commandSpan
      childParent := some id
    let childCtx := info.updateContext? ctx
    for child in children do
      writeTree out env nextId commandSpan childParent childCtx child

private def failOnErrors (messages : MessageLog) : IO Unit := do
  if messages.hasErrors then
    let errors ← (messages.toList.filter (·.severity == .error)).mapM fun message => do return ← message.toString
    throw (IO.userError ("\n".intercalate errors))

/-- Elaborate the module's source with the same import header and optional Lake setup as Lean.
    Write the info from one command at a time, so completed trees do not accumulate. -/
def run (sourceFile : System.FilePath) (moduleName : Name) (out : IO.FS.Handle)
    (setup : Option ModuleSetup := none) : IO Nat := do
  let source ← IO.FS.readFile sourceFile
  let input := Parser.mkInputContext source sourceFile.toString
  let (headerStx, parserState, messages) ← Parser.parseHeader input
  let header : HeaderSyntax := headerStx
  failOnErrors messages
  if let some cfg := setup then
    if cfg.name != moduleName then
      throw (IO.userError s!"setup is for {cfg.name}, expected {moduleName}")
    cfg.dynlibs.forM Lean.loadDynlib
  let options := Elab.async.set (setup.map (·.options.toOptions) |>.getD {}) false
  unsafe Lean.enableInitializersExecution
  let (env, messages) ← processHeaderCore header.startPos
    ((setup.bind (·.imports?)).getD header.imports)
    (header.isModule || (setup.map (·.isModule)).getD false)
    options messages input (mainModule := moduleName)
    (package? := setup.bind (·.package?)) (plugins := (setup.map (·.plugins)).getD #[])
    (arts := (setup.map (·.importArts)).getD {}) (headerStx? := some header)
  failOnErrors messages
  out.putStrLn (Json.mkObj [
    ("record", toJson "header"), ("schema", toJson "leanlink-tactic-trace"),
    ("version", toJson (1 : Nat)), ("leanVersion", toJson Lean.versionString),
    ("module", toJson moduleName.toString)
  ]).compress
  let nextId ← IO.mkRef 0
  let mut frontend : Frontend.State := {
    commandState := Command.mkState env messages options,
    parserState, cmdPos := parserState.pos
  }
  repeat
    let (done, next) ← (Frontend.processCommand.run { inputCtx := input }).run frontend
    failOnErrors next.commandState.messages
    let trace := next.commandState.infoState.substituteLazy.get
    let commandSpan := (next.commands.back?).map spanRecord |>.getD .null
    for tree in trace.trees do
      writeTree out next.commandState.env nextId commandSpan none none (tree.substitute trace.assignment)
    frontend := {
      next with
      commandState := { next.commandState with infoState := { enabled := true } }
      commands := #[]
    }
    if done then break
  let count ← nextId.get
  out.putStrLn (Json.mkObj [("record", toJson "end"), ("tactics", toJson count)]).compress
  return count

end LeanLink.TacticTrace
