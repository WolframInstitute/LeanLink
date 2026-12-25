/- What each wrapper depends on: all of it, and with the theorems taken as statements only. -/
import WolframNumberTheory
open Lean

partial def visit (env : Environment) (proofs : Bool) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some c := env.find? n | return
  let mut used := c.type.getUsedConstants
  if let some v := c.value? (allowOpaque := true) then
    if proofs || !(c matches .thmInfo _) then used := used ++ v.getUsedConstants
  if let .inductInfo i := c then used := used ++ i.ctors.toArray ++ i.all.toArray
  for m in used do visit env proofs m

run_cmd
  let env ← getEnv
  let roots := env.constants.map₁.toList.filterMap fun (n, c) =>
    if n.getPrefix == `WolframLanguage && c.isDefinition && !n.isInternal then some n else none
  let count (s : NameSet) := (s.toList.length, (s.toList.filter fun n => (env.find? n).any (·.isTheorem)).length)
  for (label, proofs) in [("with proofs", true), ("statements only", false)] do
    let (_, all) := (roots.forM (visit env proofs)).run {}
    let (total, thms) := count all
    logInfo m!"{roots.length} roots, {label}: {total} constants, {thms} theorems; axioms {all.toList.filter fun n => (env.find? n).any (·.isAxiom)}"
  for r in roots do
    let (_, s) := (visit env false r).run {}
    let (total, thms) := count s
    logInfo m!"ROOT {r} {total} {thms}"
