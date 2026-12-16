---
Template: Symbol
Name: LeanGoal
Context: Wolfram`LeanLink`
Paclet: Wolfram/LeanLink
URI: Wolfram/LeanLink/ref/LeanGoal
Keywords: [Lean, goal, target, context, proof state, hypotheses]
SeeAlso: [LeanState, LeanTactic]
RelatedGuides: [LeanLink]
---

## Usage

<code>[LeanGoal]()[*assoc*]</code> represents a single proof goal - a target proposition together with its local hypothesis context. Goals are the elements of a [LeanState]()'s `"Goals"` list.

## Details & Options

- Use `"Target"` to inspect what remains to be proved and `"Context"` to see the local hypotheses. For example, `intro` moves a binder into that context.
- The `"Case"` property gives Lean's tag for a goal, or [None]() for an untagged goal. A `case` tactic can select a branch by its tag even when another branch comes first.
- Read the current goals from the `"Goals"` property of a [LeanState]().

## Basic Examples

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

The goal of a freshly opened state:

```wl
g = s0["Goals"][[1]]
```

<!-- => LeanGoal summary box -->

Its target proposition:

```wl
g["Target"]
```

<!-- => "∀ (P : Prop), P → P" -->

Its local context - empty before any hypotheses are introduced:

```wl
g["Context"]
```

<!-- => {} -->

## Properties and Relations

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

A [LeanState]() holds one or more [LeanGoal]()s; `"GoalCount"` is the length of its `"Goals"` list.

```wl
Length[s0["Goals"]] == s0["GoalCount"]
```

<!-- => True -->
