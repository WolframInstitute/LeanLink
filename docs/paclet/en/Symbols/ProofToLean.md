---
Template: Symbol
Name: ProofToLean
Context: Wolfram`LeanLink`
Paclet: Wolfram/LeanLink
URI: Wolfram/LeanLink/ref/ProofToLean
Keywords: [Lean, proof, ProofObject, FindEquationalProof, theorem, tactic, equation]
SeeAlso: [LeanTacticReplay, LeanExportString, LeanEnvironment, LeanImportString, TypeTheoryToLean]
RelatedGuides: [LeanLink]
RelatedTutorials: [TacticProofs, LeanLinkIntro]
---

## Usage

<code>[ProofToLean]()[*proof*]</code> translates the steps of an equational [ProofObject]() into a [LeanEnvironment]() with Lean tactic proofs.

## Details & Options

- Give a proof of one first-order equation, such as a result of [FindEquationalProof]().
- The Lean source declares a carrier `U` and the operations that occur in the equations. Each theorem takes the given premises as hypotheses. All occurrences of a ground parameter refer to the same value.
- A substitution lemma is named `SL` followed by its number. A critical pair lemma is named `CPL` followed by its number. The theorem proving the original goal is named `FinalGoal`.
- [Information]()[*env*, "ProofObjectLinks"] gives the original step key and inputs for each generated theorem. The inputs refer to rows of the proof object's `"ProofDataset"`.
- [LeanExportString]() gives the generated source. Compile it with [LeanImportString]() to check the proofs in Lean, or use [LeanTacticReplay]() to check the proof object in both Lean and TypeTheory.
- An unsupported step, missing premise or invalid substitution gives a [Failure]().

## Basic Examples

Prove transitivity from two equations and translate the proof to Lean.

```wl
proof = FindEquationalProof[a == c, {a == b, b == c}];
lean = ProofToLean[proof];
Keys[lean]
```

<!-- => {"SL1", "FinalGoal"} -->

Inspect the inputs of the substitution lemma.

```wl
Information[lean, "ProofObjectLinks"]["SL1"]["Inputs"]
```

<!-- => {{"Axiom", 2}, {"Axiom", 1}} -->

The generated theorem takes both equations as hypotheses. The intermediate value `b` is shared.

```wl
LeanExportString[lean]
```

## Scope

Translate a proof using a universally quantified law.

```wl
proof = FindEquationalProof[g[x, y] == g[y, x], ForAll[{p, q}, g[p, q] == g[q, p]]];
source = LeanExportString[ProofToLean[proof]];
compiled = LeanImportString[source];
Sort[compiled["FinalGoal"]["Axioms"]]
```

<!-- => {"U", "g"} -->

Only the carrier and the binary operation appear as axioms. The commutativity law is a hypothesis of the theorem.

```wl
MatchQ[compiled["FinalGoal"]["KernelCheck"], _Success]
```

<!-- => True -->

## Properties and Relations

Check a proof with multiple intermediate equations.

```wl
proof = FindEquationalProof["Absorption", "BooleanAxioms"];
lean = ProofToLean[proof];
Last[Keys[Information[lean, "ProofObjectLinks"]]]
```

<!-- => "FinalGoal" -->

Compile all the generated lemmas and check the module.

```wl
compiled = LeanImportString[LeanExportString[lean]];
{MatchQ[compiled["FinalGoal"]["KernelCheck"], _Success],
 FreeQ[compiled["FinalGoal"]["Axioms"], "sorryAx"]}
```

<!-- => {True, True} -->
