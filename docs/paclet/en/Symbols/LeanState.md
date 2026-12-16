---
Template: Symbol
Name: LeanState
Context: Wolfram`LeanLink`
Paclet: Wolfram/LeanLink
URI: Wolfram/LeanLink/ref/LeanState
Keywords: [Lean, proof, state, goal, tactic, interactive]
SeeAlso: [LeanTactic, LeanGoal, LeanTerm, LeanEnvironment, LeanToTypeTheory, LeanTacticReplay, LeanFreeEnvironment]
RelatedGuides: [LeanLink]
---

## Usage

<code>[LeanState]()[*term*]</code> opens the [LeanTerm]() *term* as a proof goal and returns a proof state.

<code>[LeanState]()[*env*, *name*]</code> opens the constant *name* from environment *env*.

## Details & Options

- Use `"Goals"` to inspect the open [LeanGoal]() objects and `"GoalCount"` to count them. When Lean checks the finished proof, `"Complete"` is `True` and `"Axioms"` gives the names of its assumptions.
- Applying a [LeanTactic]() gives a new [LeanState](). The earlier state remains available to try a different proof.
- The `"Theorem"` property gives the original declaration name. The `"Tactics"` property gives the successful commands in order.
- [LeanTacticReplay]()[*state*] checks the commands of a completed state as a new proof of its statement. With a version of TypeTheory supporting `"Refine"` and `"CoreGoals"`, [LeanToTypeTheory]()[*state*] can also carry an unfinished proof into TypeTheory. Keep the environment open until the transfer finishes.
- Opening a theorem starts with its statement as the goal. The original theorem is still visible to tactics in its Lean environment. To check how that theorem was proved, use [LeanTacticReplay]() on its name.

## Basic Examples

The example environment bundled with the paclet:

```wl
env = LeanImport[PacletObject["Wolfram/LeanLink"]["AssetLocation", "Examples"]]
```

<!-- => LeanEnvironment summary box: 32 constants -->

Open a theorem as a goal:

```wl
s0 = LeanState[env["id_proof"]]
```

<!-- => LeanState summary box, 1 goal -->

How many goals remain:

```wl
s0["GoalCount"]
```

<!-- => 1 -->

Whether it is finished:

```wl
s0["Complete"]
```

<!-- => False -->

The first goal's target:

```wl
s0["Goals"][[1]]["Target"]
```

<!-- => "∀ (P : Prop), P → P" -->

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

Drive the proof to completion with a sequence of tactics:

```wl
finished = LeanTactic[{"intro P", "intro h", "exact h"}][s0];
{finished["Complete"], finished["Axioms"]}
```

<!-- => {True, {}} -->

Recover the exact commands and apply them to the initial state again.

```wl
commands = finished["Tactics"];
LeanTactic[commands][s0]["Complete"]
```

<!-- => True -->

The two-argument form also opens a constant directly from an environment.

```wl
LeanState[env, "modus_ponens"]["GoalCount"]
```

<!-- => 1 -->

## Possible Issues

[LeanFreeEnvironment]() releases the proof states associated with that environment. In a new kernel, import the environment again, open a fresh state and reapply the saved commands.
