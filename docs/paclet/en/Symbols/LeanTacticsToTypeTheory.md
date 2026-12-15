---
Template: Symbol
Name: LeanTacticsToTypeTheory
Context: Wolfram`LeanLink`
ContextPath: [WolframInstitute`TypeTheory`]
Paclet: Wolfram/LeanLink
URI: Wolfram/LeanLink/ref/LeanTacticsToTypeTheory
Keywords: [Lean, TypeTheory, tactic, replay, proof, induction, LeanTerm, source]
SeeAlso: [TypeTheoryToLean, LeanToTypeTheory, LeanTactic, LeanTerm, LeanImportString]
RelatedGuides: [LeanLink]
---

## Usage

<code>[LeanTacticsToTypeTheory]()[*source*, *proof*]</code> translates a Lean tactic sequence and returns the TypeTheory tactics if replay closes all goals of *proof*.

<code>[LeanTacticsToTypeTheory]()[[File]()[*path*], {*first*, *last*}, *proof*]</code> reads the indicated lines of the source file with one-based, inclusive line numbers.

<code>[LeanTacticsToTypeTheory]()[*term*, *proof*]</code> reads the authored tactic proof of the [LeanTerm]() *term*.

## Details & Options

- Give a TypeTheory proof state for the translated theorem statement. Terms in the tactics resolve against that state's environment and hypotheses.
- The source can be a multiline string, a list of strings, or [LeanTactic]()[*list*]. Write one tactic per line. An initial `by` is optional. Blank lines are ignored.
- The supported tactics are `intro`, `exact`, `apply`, `assumption`, `rfl` and one `induction` on a natural number. Arguments of `exact` and `apply` can be simple names, natural numbers or parenthesized applications. Local names take precedence over the prelude's names.
- Write the base case first. Use `case zero =>` and `case succ k ih =>` after `induction n`, or `| zero =>` and `| succ k ih =>` after `induction n with`. The successor branch introduces the predecessor and the induction hypothesis together. The translator checks both cases against the open TypeTheory goals.
- Unsupported syntax, replay errors and open goals give a [Failure](). The translator does not run a tactic search.
- The [LeanTerm]() form uses the declaration range from Lean. It needs the module source and a single outer `by` proof. Aliases, equation proofs, and unsupported tactic syntax give a [Failure]().
- A finished [TypeTheoryProof](https://www.wolframcloud.com/obj/wolframinstitute/TypeTheory#ref/TypeTheoryProof) records the tactics when used to declare a [TypeTheoryTheorem](https://www.wolframcloud.com/obj/wolframinstitute/TypeTheory#ref/TypeTheoryTheorem). The returned list can also be supplied as the theorem's `"Tactics"` option in TypeTheory 0.65.0 or later and saved in a full `.tte` export.

## Basic Examples

Translate two Lean tactic lines against a TypeTheory goal.

```wl
proof = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n]];
LeanTacticsToTypeTheory[{"intro n", "rfl"}, proof]
```

<!-- => {TypeTheoryTactic["Introduce", "n"], TypeTheoryTactic["Reflexivity"]} -->

## Scope

Compile a Lean proof of `0 + n = n`. In the successor case, `congrArg` applies `Nat.succ` to the two sides of the induction hypothesis.

```wl
lean = LeanImportString["theorem zeroPlus : ∀ n : Nat, 0 + n = n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih"]
```

<!-- => LeanEnvironment summary box: 1 constant -->

Read the source of the Lean theorem and replay its proof in the TypeTheory prelude. The prelude names for `congrArg` and `Nat.succ` are `"equalityCongruence"` and `"successor"`.

```wl
goal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n]];
steps = LeanTacticsToTypeTheory[lean["zeroPlus"], goal]
```

<!-- => {TypeTheoryTactic["Introduce", "n"], TypeTheoryTactic["Induction", "n"], TypeTheoryTactic["Reflexivity"], TypeTheoryTactic["Introduce", "k", "ih"], TypeTheoryTactic["Exact", "equalityCongruence"["successor", "ih"]]} -->

Follow the number of open goals from the initial statement through all five steps.

```wl
states = FoldList[Function[{state, step}, step[state]], goal, steps];
Length[#["Goals"]]& /@ states
```

<!-- => {1, 1, 2, 1, 1, 0} -->

Declare the theorem with the finished proof and check that it retained the translated script.

```wl
proved = TypeTheoryEnvironment[{TypeTheoryTheorem[ZeroLeftIdentity, Last[states]]}];
proved[ZeroLeftIdentity]["Tactics"] === steps
```

<!-- => True -->

Write the recorded proof back to Lean and have Lean check it.

```wl
TypeTheoryToLean[proved, ZeroLeftIdentity, "ProofStyle" -> "Tactics"]
```

<!-- => "…theorem TypeTheory.ZeroLeftIdentity … := by\n  intro n\n  induction n\n  case zero =>\n    rfl\n  case succ k ih =>\n    exact (congrArg Nat.succ ih)\n" -->

## Possible Issues

A declaration written as a proof term has no `by` script to recover.

```wl
lean = LeanImportString["theorem termOnly : True := True.intro"];
LeanTacticsToTypeTheory[lean["termOnly"], TypeTheoryProof[True]]
```

<!-- => Failure["LeanTacticSource", ...] -->
