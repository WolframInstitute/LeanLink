import LeanLink.WXF
import LeanLink.EnvStore
import LeanLink.Examples
import LeanLink.Evaluate
import LeanLink.TacticTrace

open Lean in
/-- LibraryLink returns a small WXF status. The trace itself is written as NDJSON. -/
@[export leanlink_trace_module]
def leanlinkTraceModule (source moduleName searchPath output setupPath : String) : IO ByteArray := do
  let oldSearchPath ← searchPathRef.get
  let paths := (searchPath.splitOn System.SearchPath.separator.toString).filter (· != "") |>.map System.FilePath.mk
  try
    searchPathRef.set paths
    let setup ← if setupPath.isEmpty then pure none else some <$> ModuleSetup.load ⟨setupPath⟩
    let count ← IO.FS.withFile ⟨output⟩ .write (LeanLink.TacticTrace.run ⟨source⟩ moduleName.toName · setup)
    return LeanLink.Evaluate.success (LeanLink.Evaluate.jsonToWXF (toJson count))
  catch error =>
    return LeanLink.Evaluate.failure error.toString
  finally
    searchPathRef.set oldSearchPath
