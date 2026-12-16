---
Template: TechNote
Name: TacticProofs
Title: 9. Checking Tactic Proofs in Lean and TypeTheory
Context: Wolfram`LeanLink`
ContextPath: [WolframInstitute`TypeTheory`]
Paclet: Wolfram/LeanLink
URI: Wolfram/LeanLink/tutorial/TacticProofs
Keywords: [Lean, proof, TypeTheory, tactics, independent checking, assignment, subgoal, witness, equation, ProofObject, archive]
RelatedGuides: [LeanLink]
RelatedTutorials: [LeanLinkIntro, ValuesAndProofs, CheckingMathlib]
---

A Lean proof can be shorter than the list of goals it solves. In this example, Lean chooses a witness for an existential statement while proving an equality. Inspect the two goals, check their solutions in TypeTheory and recover the Lean script. Then take an equational proof found in the Wolfram Language through both kernels and a saved TypeTheory environment.

The examples use the Lean installation managed by [InstallLeanToolchain]() and [WolframInstitute/TypeTheory](https://www.wolframcloud.com/obj/wolframinstitute/TypeTheory). They need no Mathlib installation. Lean executes tactic code during elaboration, so only use scripts and modules you trust.

## A witness determined by an equality

Every natural number is equal to some natural number. Here the witness is `a` itself. Start with the statement in TypeTheory and ask Lean to prove it.

```wl
prelude = TypeTheoryEnvironment["Prelude"];
goal = TypeTheoryProof[
    ForAll[{Typed[a, NonNegativeIntegers]},
        Exists[{Typed[n, NonNegativeIntegers]}, n == a]],
    prelude];
script = "by
  intro a
  apply Exists.intro
  · rfl";
checked = LeanTacticReplay[goal, script, "Name" -> "WitnessByEquality"];
checked["Proof"]
```

<!-- => Proof complete -->

The constructor `Exists.intro` requires both a value and a proof that the value has the required property. When `rfl` matches the two sides of the equality, Lean assigns the value `a` to the unknown witness. One line can therefore assign more than one goal.

```wl
steps = checked["Steps"];
DeleteDuplicates[Cases[Lookup[steps, "Source"], _String]]
```

TypeTheory checks the expressions assigned to the goals. The following test asks whether the initial proof environment omits the theorem being proved, whether the proof has any open goals, and which extra axioms Lean used.

```wl
name = checked["Name"];
{KeyExistsQ[checked["Proof"]["Environment"], name],
    checked["Proof"]["Goals"], checked["Axioms"]}
```

<!-- => {False, {}, {}} -->

With `"Refine"`, TypeTheory checks each assignment while leaving typed holes for unfinished goals. On versions without that tactic, [LeanTacticReplay]() uses `"StepLemmas"` and checks separate definitions whose arguments represent the unfinished goals. In both cases the theorem stores the actions that TypeTheory checked.

```wl
proved = checked["Environment"];
proved[name]["Tactics"] === checked["Tactics"]
```

<!-- => True -->

Ask for the tactic proof in Lean. [TypeTheoryToLean]() compares the saved steps with the proof from the original source and has Lean check the regenerated theorem. The string contains the theorem statement as well as the `by` block.

```wl
source = TypeTheoryToLean[proved, name, "ProofStyle" -> "Tactics"];
StringEndsQ[source, script <> "\n"]
```

<!-- => True -->

Keep the source alongside the proof if you plan to do this in another session. Load the reviewed source with [LeanImportString]() and pass that environment as `"LeanEnvironment"` to [TypeTheoryToLean](). Opening an archive alone gives no instruction to execute a Lean script.

## Recording a different proof in Lean

Open the exported statement in both systems. With `"ProofStyle" -> "Goal"`, LeanLink imports just the proposition and its dependencies into TypeTheory. Check that the proof starts with one open goal and that the answer is absent.

```wl
lean = LeanImportString[source];
exercise = LeanToTypeTheory[lean, checked["Name"], "ProofStyle" -> "Goal"];
{Length[exercise["Goals"]], KeyExistsQ[exercise["Environment"], checked["Name"]]}
```

<!-- => {1, False} -->

This time give Lean the witness and the equality proof together.

```wl
start = LeanState[lean, checked["Name"]];
finished = LeanTactic[{"intro a", "exact ⟨a, rfl⟩"}][start];
commands = finished["Tactics"]
```

<!-- => {LeanTactic["intro a"], LeanTactic["exact ⟨a, rfl⟩"]} -->

A completed state can be checked directly. Lean elaborates the commands again under a fresh theorem name. TypeTheory checks the assignments without the original theorem.

```wl
copy = LeanTacticReplay[finished, "Name" -> "ExplicitWitness"];
{copy["Proof"]["Goals"], KeyExistsQ[copy["Environment"], checked["Name"]]}
```

<!-- => {{}, False} -->

The commands are ordinary Wolfram expressions. Free the original environment and replay them against the starting statement. This second proof has no open goals and needs no axioms.

```wl
LeanFreeEnvironment[lean];
second = LeanTacticReplay[exercise, LeanTactic[commands]];
{second["Proof"]["Goals"], second["Axioms"]}
```

<!-- => {{}, {}} -->

## Continuing an unfinished proof

Suppose you have already applied the constructor in a live Lean session. With TypeTheory's `"Refine"` and `"CoreGoals"`, [LeanToTypeTheory]() can read the assignments already made and leave you at the same two open goals. The earlier Lean state remains available. The transfer needs the original environment, so complete it before calling [LeanFreeEnvironment]().

```wl
lean = LeanImportString[source];
start = LeanState[lean, checked["Name"]];
middle = LeanTactic[{"intro a", "apply Exists.intro"}][start];
{middle["Theorem"], middle["GoalCount"]}
```

<!-- => {"WitnessByEquality", 2} -->

On a version with individual steps, choose the witness in Lean and finish with TypeTheory. Otherwise close the proof in Lean first and transfer the complete script. In both cases the returned proof is complete.

```wl
continued = WithCleanup[
    If[MemberQ[goal["Properties"], "CoreGoals"],
        openProof = LeanToTypeTheory[middle];
        chosen = LeanTactic["case w => exact a"][openProof];
        TypeTheoryTactic["Reflexivity"][chosen],
        complete = LeanTactic["rfl"][middle];
        LeanTacticReplay[complete]["Proof"]],
    LeanFreeEnvironment[lean]];
continued["Goals"]
```

<!-- => {} -->

## Choosing the witness explicitly

If your version of TypeTheory supports `"CoreGoals"` and `"Refine"`, you can interleave individual Lean and TypeTheory tactics. Introduce `a` in TypeTheory, open the two constructor goals in Lean and select the witness by its case tag `w`. TypeTheory can then finish by reflexivity. On older versions the example gives the complete script to Lean.

```wl
explicit = If[MemberQ[goal["Properties"], "CoreGoals"],
    started = TypeTheoryTactic["Introduce", a][goal];
    pending = LeanTactic["apply Exists.intro"][started];
    chosen = LeanTactic["case w => exact a"][pending];
    TypeTheoryTactic["Reflexivity"][chosen],
    LeanTacticReplay[goal, "by intro a; exact ⟨a, rfl⟩"]["Proof"]];
explicit["Goals"]
```

<!-- => {} -->

A fixed choice of zero would have to work for every `a`. Lean cannot close that equality by reflexivity.

```wl
FailureQ[Quiet[LeanTacticReplay[goal, "by intro a; exact ⟨0, rfl⟩"]]]
```

<!-- => True -->

## From an equational search to a tactic proof

Consider the identity $(a+b)+c=b+(a+c)$ over the integers. Ask TypeTheory to find a proof, then take the [ProofObject]() from the search result.

```wl
search = TypeTheoryFindProof[ForAll[
    {Typed[a, Integers], Typed[b, Integers], Typed[c, Integers]},
    (a + b) + c == b + (a + c)], "Integers"];
equations = search["ProofObject"];
Head[equations]
```

<!-- => ProofObject -->

A [ProofObject]() records how one equation follows from others. [LeanTacticReplay]() uses those inferences to generate a Lean tactic proof for each derived equation. The input equations become hypotheses. TypeTheory checks the generated steps and records which inference produced each theorem. The last theorem is named `FinalGoal`.

```wl
replayed = LeanTacticReplay[equations];
derived = Select[Keys[Normal[equations["ProofDataset"]]],
    ! MemberQ[{"Axiom", "Hypothesis"}, First[#]]&];
Lookup[Values[replayed["Links"]], "Key"] === derived
```

<!-- => True -->

## Checking an archive

Export the full environment to a temporary file. Open the saved file with checking enabled and verify that the recovered environment reports a successful check.

```wl
archive = FileNameJoin[{$TemporaryDirectory, CreateUUID[] <> ".tte"}];
WithCleanup[
    Export[archive, replayed["Environment"]];
    reopened = TypeTheoryEnvironment[File[archive], "Check" -> True];
    Information[reopened, "Provenance"]["Checked"],
    If[FileExistsQ[archive], DeleteFile[archive]]]
```

<!-- => True -->

Compare the recorded tactic sequence for every derived equation. The final theorem also retains the input [ProofObject]() in its annotation, inside [HoldComplete]().

```wl
final = LeanTacticTrace[reopened, "FinalGoal"];
{AllTrue[Keys[replayed["Proofs"]],
    reopened[#]["Tactics"] === replayed["Proofs"][#]["Tactics"]&],
    With[{original = equations}, final["InputProof"] === HoldComplete[original]]}
```

<!-- => {True, True} -->

Which two equations did the last inference use? Read their keys from the stored link. This lookup, like the comparison above, works without a running Lean kernel.

```wl
final["ProofObject"]["Inputs"]
```

Regenerate the Lean module from the original proof object. LeanLink checks that the saved derivation agrees with the input. The final comparison tests whether every character in the regenerated script matches the script that LeanLink first generated.

```wl
TypeTheoryToLean[reopened, equations] === replayed["Source"]
```

<!-- => True -->
