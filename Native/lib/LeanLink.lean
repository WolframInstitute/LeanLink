import LeanLink.WXF
import LeanLink.EnvStore
import LeanLink.Examples
import LeanLink.Evaluate
import LeanLink.TacticTrace

open Lean in
/-- LibraryLink returns a small WXF status. The trace itself is written as NDJSON. -/
private def writeModuleTrace (source moduleName searchPath output setupPath : String)
    (theorems : Option (Array String)) : IO ByteArray := do
  let oldSearchPath ← searchPathRef.get
  let paths := (searchPath.splitOn System.SearchPath.separator.toString).filter (· != "") |>.map System.FilePath.mk
  try
    searchPathRef.set paths
    let setup ← if setupPath.isEmpty then pure none else some <$> ModuleSetup.load ⟨setupPath⟩
    let count ← IO.FS.withFile ⟨output⟩ .write (LeanLink.TacticTrace.run ⟨source⟩ moduleName.toName · setup theorems)
    return LeanLink.Evaluate.success (LeanLink.Evaluate.jsonToWXF (toJson count))
  catch error =>
    return LeanLink.Evaluate.failure error.toString
  finally
    searchPathRef.set oldSearchPath

@[export leanlink_trace_module]
def leanlinkTraceModule (source moduleName searchPath output setupPath : String) : IO ByteArray :=
  writeModuleTrace source moduleName searchPath output setupPath none

@[export leanlink_proof_trace]
def leanlinkProofTrace (source moduleName searchPath output setupPath names : String) : IO ByteArray :=
  writeModuleTrace source moduleName searchPath output setupPath
    (some (if names.isEmpty then #[] else (names.splitOn "\n").toArray))

open Lean in
/-- Check one interactive Lean tactic in a loaded environment. The new
    command state, locals and metavariables are private to the call. -/
@[export leanlink_step_goal]
def leanlinkStepGoal (handle : UInt64) (request : String) : IO ByteArray := do
  let some (env, path?) ← LeanLink.loadedEnvironment? handle
    | return LeanLink.Evaluate.failure "the Lean environment was released"
  let old ← searchPathRef.get
  try
    if let some path := path? then searchPathRef.set path
    -- Mirror the frontend's setMainModule. In particular run_tac can
    -- demand lazy realizations of imported constants while compiling.
    let env := env.setMainModule `LeanLinkStep
    let decl := Name.str `LeanLinkStep ("request" ++ toString (hash request))
    let req : LeanLink.TacticProof.GoalRequest ← IO.ofExcept (Json.parse request >>= fromJson?)
    let source := "by\n  " ++ req.tactic.replace "\n" "\n  " ++ "\n"
    let types ← req.scopes.mapM fun scope => IO.ofExcept (Parser.runParserCategory env `term scope.type "<LeanTacticType>")
    let tac ← IO.ofExcept (Parser.runParserCategory env `term source "<LeanTactic>")
    let state := Elab.Command.mkState env {} (Elab.async.set {} false)
    let cmd := Elab.Command.liftTermElabM (LeanLink.TacticProof.runGoal decl req types tac)
    let ((value, extra?), after) ← LeanLink.Evaluate.runCommand cmd state (FileMap.ofString source) 0 (← IO.CancelToken.new)
    if after.messages.hasErrors then return LeanLink.Evaluate.failure (← LeanLink.Evaluate.errorText after.messages)
    let value ← match extra? with
      | none => pure value
      | some extra => do
        let h ← LeanLink.storeEnvironment extra
        pure (value.setObjVal! "auxiliaryEnvironment" (toJson h.toNat))
    return LeanLink.Evaluate.success (LeanLink.Evaluate.jsonToWXF value)
  catch error =>
    return LeanLink.Evaluate.failure error.toString
  finally
    searchPathRef.set old

open Lean in
/-- Return the recorded path or one typed transition, without re-running
    any user tactic. Both endpoints must belong to this live environment. -/
@[export leanlink_state_step]
def leanlinkStateStep (handle stateId mode : UInt64) : IO ByteArray := do
  let some (base, _) ← LeanLink.loadedEnvironment? handle
    | return LeanLink.Evaluate.failure "the Lean environment was released"
  let some state ← LeanLink.storedProofState? handle stateId
    | return LeanLink.Evaluate.failure "invalid or released proof state"
  try
    if mode == 0 then
      let mut path := #[]
      let mut current := state
      let mut id := stateId
      while current.parent != 0 do
        if id <= current.parent then return LeanLink.Evaluate.failure "invalid proof ancestry"
        path := path.push (Json.mkObj [("id", toJson id.toNat), ("source", toJson current.command)])
        id := current.parent
        let some parent ← LeanLink.storedProofState? handle id
          | return LeanLink.Evaluate.failure "missing proof ancestor"
        current := parent
      let goals ← state.goals.toArray.mapM (LeanLink.goalToWXF state.env state.metaState)
      return LeanLink.Evaluate.success (WXF.wlAssociation #[
        (WXF.string "name", WXF.string state.theoremName.toString),
        (WXF.string "levels", WXF.wlList (state.levels.toArray.map fun n => WXF.string n.toString)),
        (WXF.string "path", LeanLink.Evaluate.jsonToWXF (Json.arr path.reverse)),
        (WXF.string "axioms", WXF.wlList (state.axioms.map fun n => WXF.string n.toString)),
        (WXF.string "goals", WXF.wlList goals)])
    let some prev ← LeanLink.storedProofState? handle state.parent
      | return LeanLink.Evaluate.failure "no previous proof state"
    let (response, extra?) ← LeanLink.TacticProof.savedTransition base prev state
    let mut value := response
    if let some extra := extra? then
      let h ← LeanLink.storeEnvironment extra
      value := value.setObjVal! "auxiliaryEnvironment" (toJson h.toNat)
    return LeanLink.Evaluate.success (LeanLink.Evaluate.jsonToWXF value)
  catch error =>
    return LeanLink.Evaluate.failure error.toString
