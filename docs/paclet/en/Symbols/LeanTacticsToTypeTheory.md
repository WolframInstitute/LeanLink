---
Template: Symbol
Name: LeanTacticsToTypeTheory
Context: Wolfram`LeanLink`
ContextPath: [WolframInstitute`TypeTheory`]
Paclet: Wolfram/LeanLink
URI: Wolfram/LeanLink/ref/LeanTacticsToTypeTheory
Keywords: [Lean, TypeTheory, tactic, replay, proof]
SeeAlso: [LeanTactic, LeanToTypeTheory, TypeTheoryToLean]
RelatedGuides: [LeanLink]
---

## Usage

<code>[LeanTacticsToTypeTheory]()[*source*, *proof*]</code> translates a Lean tactic sequence and returns the TypeTheory tactics if replay closes all goals of *proof*.

<code>[LeanTacticsToTypeTheory]()[[File]()[*path*], {*first*, *last*}, *proof*]</code> reads the indicated lines of the source file with one-based, inclusive line numbers.

<code>[LeanTacticsToTypeTheory]()[*term*, *proof*]</code> reads the authored tactic proof of the [LeanTerm]() *term*.

## Details & Options

- Give a TypeTheory proof state for the translated theorem statement. Terms in the tactics resolve against that state's environment and hypotheses.
- The source can be a multiline string, a list of strings, or [LeanTactic]()[*list*]. Write one tactic per line, optionally starting with a line containing only `by`. Blank lines are ignored.
- The supported tactics are `intro`, `exact`, `apply`, `assumption`, and `rfl`. Arguments are simple names or, for `exact` and `apply`, applications of names with parentheses and natural number arguments. The translator gives a [Failure]() for unsupported syntax, replay errors, or open goals.
- The [LeanTerm]() form uses the declaration range from Lean. It needs the module source and a single outer `by` proof. Aliases, equation proofs, and unsupported tactic syntax give a [Failure]().
- A finished [TypeTheoryProof](https://www.wolframcloud.com/obj/wolframinstitute/TypeTheory#ref/TypeTheoryProof) records the tactics when used to declare a [TypeTheoryTheorem](https://www.wolframcloud.com/obj/wolframinstitute/TypeTheory#ref/TypeTheoryTheorem). The returned list can also be supplied as the theorem's `"Tactics"` option in TypeTheory 0.65.0 or later and saved in a full `.tte` export.

## Basic Examples

Translate two Lean tactic lines against a TypeTheory goal:

```wl
proof = TypeTheoryProof[ForAll[{n}, n + 0 == n]];
LeanTacticsToTypeTheory[{"intro n", "rfl"}, proof]
```

<!-- => {TypeTheoryTactic["Introduce", "n"], TypeTheoryTactic["Reflexivity"]} -->
