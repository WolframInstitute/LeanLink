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
