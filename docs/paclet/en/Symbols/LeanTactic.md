---
Template: Symbol
Name: LeanTactic
Context: Wolfram`LeanLink`
ContextPath: [WolframInstitute`TypeTheory`]
Paclet: Wolfram/LeanLink
URI: Wolfram/LeanLink/ref/LeanTactic
Keywords: [Lean, tactic, proof, state, intro, exact, apply]
SeeAlso: [LeanState, LeanGoal, LeanConst, LeanTacticReplay, LeanTacticsToTypeTheory, TypeTheoryToLean]
RelatedGuides: [LeanLink]
RelatedTutorials: [TacticProofs]
---

## Usage

<code>[LeanTactic]()[*tac*]</code> represents a Lean tactic given as a source string such as `"intro P"` or `"exact h"`.

<code>[LeanTactic]()[*name*, *args*]</code> builds a structured tactic from a Lean-native name and arguments.

<code>[LeanTactic]()[{*tac1*, *tac2*, ...}]</code> is a tactic sequence.

<code>[LeanTactic]()[*tac*][*state*]</code> applies a tactic to a [LeanState]() and gives the new [LeanState]().

<code>[LeanTactic]()[*tac*][*proof*]</code> runs a Lean tactic on the open goals of a `TypeTheoryProof` and gives the new proof after TypeTheory checks the step.

## Details & Options

- For a `TypeTheoryProof`, Lean's parser and elaborator run the tactic. TypeTheory checks each assignment, including the types of its open goals. A tactic that leaves an invalid assignment or uses `sorry` gives a [Failure](). Only run tactics and load environments you trust.
- Interactive TypeTheory steps require a version of WolframInstitute/TypeTheory with `"CoreGoals"`, `"Refine"`, `"Focus"` and `"Clear"`. Use [LeanTacticReplay]() with a complete `by` block if your version lacks these features.
- <code>[LeanTactic]()[*tac*][*proof*, "LeanEnvironment" -> *env*]</code> uses tactic extensions from a live [LeanEnvironment](). Use `"Include" -> {name1, name2, …}` to include additional TypeTheory declarations.
- On a [LeanState](), Lean elaborates the tactic using the extensions loaded in the environment. This includes tactics defined by the project. A rejected step gives [$Failed]() and a `LeanTactic::err` message. The `"Tactics"` property of the resulting state records the commands that succeeded.
- When importing with `"LoadExtensions" -> False`, only the basic operations `intro`, `intros`, `exact`, `apply`, `assumption`, `rfl`, `constructor` and `trivial` are available. In that mode `exact` accepts a name or an application of names such as `exact hPQ hP`.
- The string form writes the tactic as in Lean. The structured form names a tactic and supplies its arguments as Wolfram values: <code>[LeanTactic]()["intro", {"P", "h"}]</code>, <code>[LeanTactic]()["exact", [LeanConst]()["h"]]</code>.
- A list applies tactics from left to right and stops at the first failure. On a `TypeTheoryProof` the list can mix Lean strings, [LeanTactic]() expressions and `TypeTheoryTactic` expressions.
- Each step returns a new state. The original state remains available to try a different proof.

## Basic Examples

A tactic as a value:

```wl
LeanTactic["intro P"]
```

<!-- => LeanTactic["intro P"] -->

The example environment bundled with the paclet:

```wl
env = LeanImport[PacletObject["Wolfram/LeanLink"]["AssetLocation", "Examples"]]
```

<!-- => LeanEnvironment summary box: 32 constants -->

Its identity theorem, opened as a proof state:

```wl
s0 = LeanState[env["id_proof"]]
```

<!-- => 1 goal: ⊢ ∀ (P : Prop), P → P -->

Apply a sequence to the proof state:

```wl
s1 = LeanTactic[{"intro P", "intro h", "exact h"}][s0]
```

<!-- => No goals -->

It closes the goal:

```wl
s1["Complete"]
```

<!-- => True -->

## Scope

The example environment bundled with the paclet:

```wl
env = LeanImport[PacletObject["Wolfram/LeanLink"]["AssetLocation", "Examples"]]
```

<!-- => LeanEnvironment summary box: 32 constants -->

Its identity theorem, opened as a proof state:

```wl
s0 = LeanState[env["id_proof"]]
```

<!-- => 1 goal: ⊢ ∀ (P : Prop), P → P -->

Step one tactic at a time, threading the state. Introduce the proposition:

```wl
s1 = LeanTactic["intro P"][s0]
```

<!-- => 1 goal: P : Prop ⊢ P → P -->

Then the hypothesis:

```wl
s2 = LeanTactic["intro h"][s1]
```

<!-- => 1 goal: P : Prop, h : P ⊢ P -->

And close the goal with the hypothesis:

```wl
s3 = LeanTactic["exact h"][s2]
```

<!-- => No goals -->

The proof is complete:

```wl
s3["Complete"]
```

<!-- => True -->

The structured form names the tactic and passes arguments as Wolfram values:

```wl
LeanTactic["exact", LeanConst["h"]]
```

<!-- => exact h -->

It applies to a state as a string tactic does. After two structured `intro` steps, it closes the identity's goal:

```wl
LeanTactic["exact", LeanConst["h"]][LeanTactic["intro", {"h"}][LeanTactic["intro", {"P"}][s0]]]
```

<!-- => No goals -->

---

A Lean tactic and a TypeTheory tactic can contribute to the same proof. Start with a goal about natural numbers.

```wl
goal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n],
    TypeTheoryEnvironment["Prelude"]];
interactive = MemberQ[goal["Properties"], "CoreGoals"];
```

Introduce `n` in TypeTheory and simplify in Lean. On an earlier version of TypeTheory, check both steps as one Lean script.

```wl
proof = If[interactive,
    LeanTactic[{TypeTheoryTactic["Introduce", n], "simp"}][goal],
    LeanTacticReplay[goal, "by intro n; simp"]["Proof"]]
```

<!-- => Proof complete -->

The original goal is still open, and the new proof has no open goals.

```wl
Length /@ {goal["Goals"], proof["Goals"]}
```

<!-- => {1, 0} -->
