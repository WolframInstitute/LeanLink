---
Template: Symbol
Name: LeanTacticReplay
Context: Wolfram`LeanLink`
ContextPath: [WolframInstitute`TypeTheory`]
Paclet: Wolfram/LeanLink
URI: Wolfram/LeanLink/ref/LeanTacticReplay
Keywords: [Lean, proof, tactic, replay, TypeTheory, ProofObject, goal, induction, assignment]
SeeAlso: [LeanTactic, LeanTacticsToTypeTheory, LeanToTypeTheory, TypeTheoryToLean, LeanTacticTrace, ProofToLean, LeanImportString]
RelatedGuides: [LeanLink]
RelatedTutorials: [TacticProofs, LeanLinkIntro, CheckingMathlib]
---

## Usage

<code>[LeanTacticReplay]()[*goal*, *script*]</code> checks a Lean `by` proof of a fresh `TypeTheoryProof` goal and gives the completed proof, tactics, environment and Lean source.

<code>[LeanTacticReplay]()[*goal*, [LeanTactic]()[*commands*]]</code> checks a sequence of Lean commands as a single proof of *goal*.

<code>[LeanTacticReplay]()[*env*, *name*]</code> replays a Lean theorem's tactic proof in TypeTheory and gives the checked proof, the recorded tactics and the source of each step.

<code>[LeanTacticReplay]()[*env*, {*name1*, *name2*, ...}]</code> checks several theorems together and gives their proofs and the environment containing them.

<code>[LeanTacticReplay]()[*env*, [All]()]</code> checks the visible theorem tactic proofs from the modules explicitly imported into *env*.

<code>[LeanTacticReplay]()[*state*]</code> replays the commands of a completed [LeanState]() as a new proof of its statement.

<code>[LeanTacticReplay]()[*term*]</code> checks the tactic proof of a [LeanTerm]().

<code>[LeanTacticReplay]()[*proof*]</code> checks the derived equations of an equational [ProofObject]() in Lean and TypeTheory.

## Details & Options

- Start with a new `TypeTheoryProof` that has no recorded steps. Give the complete `by` block as a string or wrap the commands from a [LeanState]() in [LeanTactic](). The checked proof keeps the goal's statement and universe parameters. Its environment can include additional declarations needed by the tactics.
- To replay a theorem that already exists in Lean, give a live [LeanEnvironment]() from [LeanImport]() or [LeanImportString](). LeanLink needs the original module source, the Lean toolchain and the built imports. Elaboration can run Lean code. Use sources you trust.
- LeanLink first asks Lean's kernel to check the declaring module. It rejects a theorem that depends on `sorryAx`, including through another theorem.
- Inspect `"Axioms"` before relying on a replay. For example, `native_decide` and `bv_decide` can introduce a named axiom for a native computation. TypeTheory retains that assumption. To ask Lean to reduce a decidable statement in the kernel, use `decide +kernel`.
- Lean tactics assign expressions to goals. An expression can refer to new goals, each with its own local hypotheses and type. LeanLink reads these assignments from Lean's elaborator, checks their links and translates the expressions into TypeTheory. Each target is absent from the environment used to prove it.
- [All]() selects declarations with tactic events in the explicitly imported modules. It respects the name filter of the [LeanEnvironment](). A term-only declaration has no tactic event to select.
- A tactic such as `omega` can close a goal in one assignment. A single `induction` can create several assignments. This checks the mathematical steps produced by Lean, without requiring TypeTheory to implement Lean's search procedure.
- A macro can generate several internal tactics. When the expansion contains only generated actions, the step can carry an `"Expansion"` list of event identifiers. Tactics supplied as arguments to the macro keep their own steps. A failed alternative of `first` or `try` cannot supply a committed assignment.
- When a tactic only rearranges goals or checks a condition, its event can appear in the trace without a corresponding assignment. Use `"Trace"` to inspect these events and `"Steps"` to follow the assignments.
- A successful replay of one theorem gives an [Association]() with the following entries.

| Entry | Value |
|---|---|
| <code>"Proof"</code> | The completed [TypeTheoryProof](https://www.wolframcloud.com/obj/wolframinstitute/TypeTheory#ref/TypeTheoryProof). |
| <code>"Environment"</code> | The TypeTheory environment after checking the new theorem. |
| <code>"Tactics"</code> | The list of TypeTheory tactics recorded on the theorem. |
| <code>"Steps"</code> | Links from Lean goal identifiers, branches and source spans to positions in that list. |
| <code>"Source"</code> | The original Lean command declaring the theorem. |
| <code>"Trace"</code> | The assignment graph recorded during elaboration. |
| <code>"Axioms"</code> | The axioms on which the Lean theorem depends. |
| <code>"Method"</code> | The replay method used. |

- For a list of names, `"Proofs"` maps each name to its result and `"Environment"` is shared. For a [ProofObject](), `"Links"` connects each derived equation to the original inference and its premises.
- For a fresh goal, `"LeanSource"` contains the theorem and its proof. For a [ProofObject](), the final theorem's `"LeanLink"` annotation stores the original object under `"InputProof"`, wrapped in [HoldComplete]().
- The options `"Name"`, `"Include"` and `"LeanEnvironment"` apply to a fresh goal. The options `"Environment"`, `"Trace"` and `"ModuleSetup"` apply to replay from a Lean environment.

| Option | Default | Effect |
|---|---|---|
| [Method]() | [Automatic]() | Use `"Refine"` when TypeTheory supports it and `"StepLemmas"` otherwise. |
| <code>"Name"</code> | `"TypeTheory.LeanLinkGoal"` | Name the theorem generated from a fresh goal. |
| <code>"Include"</code> | `{}` | Make additional TypeTheory declarations available to the proof of a fresh goal. |
| <code>"LeanEnvironment"</code> | [None]() | Supply imports and tactic extensions for a fresh goal. |
| <code>"Environment"</code> | [Automatic]() | The TypeTheory environment to extend. It must omit the requested theorems. Any shared declarations must agree with the checked Lean dependencies. |
| <code>"Trace"</code> | [Automatic]() | Compare the fresh capture with a supplied record, association of records or trace file. |
| <code>"ModuleSetup"</code> | [None]() | A [File]() containing Lean's module setup JSON. |
| <code>"NamedTactics"</code> | [False]() | Record the named TypeTheory tactic of each authored Lean tactic it can verify. Needs `"Refine"`. |

- Tactics can invoke decision procedures, automation or user-defined macros. Lean runs the tactic. TypeTheory checks what it assigned to the goals. The recorded steps describe these assignments, so one line of source can account for several steps.
- A solver can run checks on private goals and use only some results in its answer. The step's `"Expansion"` lists the generated events. TypeTheory checks the solver's assignment to the original goal.
- With `"Refine"`, each assignment is checked against its goal with typed holes for the remaining work. A `"Focus"` step can select a goal by identifier, for example to choose a witness before proving a fact about it.
- With `"NamedTactics" -> True`, LeanLink also tries the named TypeTheory tactic of each authored Lean tactic, such as `"Rewrite"` for a rule of `rw`, `"Introduce"` for `intro` or `"Apply"` of `Iff.refl` for the `rfl` that ends `rw` on an `↔` goal. A tactic is applied to the state the step started from. It is kept only when it leaves the goals of the checked step. The step then has a `"Named"` entry with the Lean text, the tactics, how the text was read and how the goals matched. A rewrite rule can be read with its arguments taken from the checked step. The checked tactics are unchanged.
- With `"StepLemmas"`, TypeTheory checks each assignment as a definition with parameters for its open goals. The proof uses `"Apply"` and `"Exact"` to combine these definitions. A dependent argument can be supplied within another step.
- A missing source, a term-only proof, an unresolved goal or an inconsistent trace gives a [Failure](). Use [LeanToTypeTheory]() to check ordinary proof terms.
- Lean kernel exports and WXF slices contain declarations. Recovering a tactic script requires either the source of the Lean proof or a recorded script. In a project with custom tactics, supply the imports and parser extensions used by the source.

## Basic Examples

Prove that adding zero on the left preserves a natural number.

```wl
goal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n],
    TypeTheoryEnvironment["Prelude"]];
checked = LeanTacticReplay[goal, "by intro n; simp", "Name" -> "ZeroPlus"];
checked["Proof"]
```

<!-- => Proof complete -->

Check that the theorem has been added and stores the steps that closed the proof.

```wl
checked["Environment"]["ZeroPlus"]["Tactics"] === checked["Tactics"]
```

<!-- => True -->

Read back the script and check it in Lean.

```wl
TypeTheoryToLean[checked["Environment"], "ZeroPlus",
    "ProofStyle" -> "Tactics"] === checked["LeanSource"]
```

<!-- => True -->

---

Check a proof that swaps the two parts of a conjunction.

```wl
lean = LeanImportString["theorem swapParts (p q : Prop) (h : p ∧ q) : q ∧ p := by
  obtain ⟨hp, hq⟩ := h
  constructor
  · exact hq
  · exact hp"];
result = LeanTacticReplay[lean, "swapParts"];
result["Proof"]["Goals"]
```

<!-- => {} -->

The checked theorem carries the same tactics.

```wl
result["Environment"]["swapParts"]["Tactics"] === result["Tactics"]
```

<!-- => True -->

Inspect the distinct pieces of source attached to the assignments.

```wl
DeleteDuplicates[Cases[Lookup[result["Steps"], "Source"], _String]]
```

## Scope

Ask Lean to prove the successor case first. Each branch retains its own identifier.

```wl
lean = LeanImportString["theorem zeroPlus (n : Nat) : 0 + n = n := by
  induction n with
  | succ k ih => exact congrArg Nat.succ ih
  | zero => rfl"];
result = LeanTacticReplay[lean, "zeroPlus"];
Cases[Lookup[result["Steps"], "Case"], _String]
```

<!-- => {"succ", "zero"} -->

Write the original tactic script back to Lean. The export checks the saved proof against a fresh replay and asks Lean to check the generated module.

```wl
TypeTheoryToLean[result["Environment"], "zeroPlus", "ProofStyle" -> "Tactics", "LeanEnvironment" -> lean]
```

---

Record the named TypeTheory tactic of each Lean tactic. LeanLink keeps a named tactic only when it leaves the same goals as the checked step.

```wl
lean = LeanImportString["theorem addZeroOf (a b : Nat) : a = b → a + 0 = b := by
  intro h
  rw [Nat.add_zero, h]"];
result = LeanTacticReplay[lean, "addZeroOf", "NamedTactics" -> True];
Cases[result["Steps"], KeyValuePattern["Named" -> named_] :> named["Lean"] -> named["Tactics"]]
```

<!-- => {"intro h" -> {TypeTheoryTactic["Introduce", "h"]}, "rw [Nat.add_zero]" -> {TypeTheoryTactic["Rewrite", "Nat.add_zero", "LeftToRight"]}, "rw [h]" -> {TypeTheoryTactic["Rewrite", "h", "LeftToRight"]}, "]" -> {TypeTheoryTactic["Reflexivity"]}} -->

The checked script is the same with and without the names.

```wl
result["Tactics"] === LeanTacticReplay[lean, "addZeroOf"]["Tactics"]
```

<!-- => True -->

---

Record a proof interactively in Lean. The list includes both the introduction and the simplification.

```wl
lean = LeanImportString["theorem addExample (n : Nat) : 0 + n = n := by simp"];
start = LeanState[lean, "addExample"];
finished = LeanTactic[{"intro n", "simp"}][start];
commands = finished["Tactics"]
```

<!-- => {LeanTactic["intro n"], LeanTactic["simp"]} -->

Check the completed state directly. The new proof must be independent of the original answer.

```wl
copy = LeanTacticReplay[finished, "Name" -> "MyProof"];
{copy["Proof"]["Goals"], KeyExistsQ[copy["Environment"], "addExample"]}
```

<!-- => {{}, False} -->

You can also release the original environment and check the same commands in a fresh goal with TypeTheory's prelude.

```wl
LeanFreeEnvironment[lean];
goal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n],
    TypeTheoryEnvironment["Prelude"]];
replay = LeanTacticReplay[goal, LeanTactic[commands]];
{replay["Proof"]["Goals"], replay["Axioms"]}
```

<!-- => {{}, {"propext"}} -->

Check that the theorem exports with the same script.

```wl
TypeTheoryToLean[replay["Environment"], replay["Name"], "ProofStyle" -> "Tactics"] === replay["LeanSource"]
```

<!-- => True -->

---

Follow a substitution step from an equational proof into its checked theorem.

```wl
equations = FindEquationalProof[a == c, {a == b, b == c}];
checked = LeanTacticReplay[equations];
checked["Links"]["FinalGoal"]["Inputs"]
```

<!-- => {{"Hypothesis", 1}, {"SubstitutionLemma", 1}} -->

Compare the saved input with the proof used to derive the final goal.

```wl
annotation = Information[TypeTheoryTerm["FinalGoal", checked["Environment"]], "Annotation"];
With[{original = equations}, annotation["LeanLink"]["InputProof"] === HoldComplete[original]]
```

<!-- => True -->

Regenerate the Lean source from the original proof object.

```wl
TypeTheoryToLean[checked["Environment"], equations] === checked["Source"]
```

<!-- => True -->

## Possible Issues

After opening a saved environment in a new kernel, supply the original trusted Lean source again with `"LeanEnvironment" -> LeanImportString[source]` when exporting a replayed theorem. LeanLink never runs tactic text taken from an archive.

A script that leaves an open goal fails.

```wl
goal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n],
    TypeTheoryEnvironment["Prelude"]];
Quiet[FailureQ[LeanTacticReplay[goal, "by intro n"]]]
```

<!-- => True -->

---

A proof given entirely as a term has no tactic script to replay.

```wl
lean = LeanImportString["theorem direct (p : Prop) (h : p) : p := h"];
First[LeanTacticReplay[lean, "direct"]]
```

<!-- => "NoTacticProof" -->
