---
Template: Symbol
Name: TypeTheoryToLean
Context: Wolfram`LeanLink`
ContextPath: [WolframInstitute`TypeTheory`]
Paclet: Wolfram/LeanLink
URI: Wolfram/LeanLink/ref/TypeTheoryToLean
Keywords: [Lean, TypeTheory, export, tactics, induction, source, kernel, proof checking, axioms, classical logic, Calculus of Inductive Constructions]
SeeAlso: [LeanTacticReplay, LeanTacticsToTypeTheory, LeanToTypeTheory, LeanImportString, LeanExportString, LeanEnvironment]
RelatedGuides: [LeanLink]
RelatedTutorials: [TacticProofs]
---

## Usage

<code>[TypeTheoryToLean]()[*env*, *name*]</code> gives Lean 4 source declaring the constant *name* of the [TypeTheoryEnvironment](https://www.wolframcloud.com/obj/wolframinstitute/TypeTheory#ref/TypeTheoryEnvironment) *env*, with every constant it depends on that Lean does not have, for [LeanImportString]() to compile and Lean's kernel to check.

<code>[TypeTheoryToLean]()[*env*, {*name1*, *name2*, ...}]</code> gives the source for several constants.

<code>[TypeTheoryToLean]()[*env*, *name*, "ProofStyle" -> "Tactics"]</code> writes the recorded tactics of a theorem as a Lean `by` proof and checks it in Lean.

<code>[TypeTheoryToLean]()[*env*, *object*]</code> rechecks the equations of the original [ProofObject]() against the tactics saved by [LeanTacticReplay]() and gives the Lean source.

## Details & Options

- By default the declarations are read back from the [WolframInstitute/TypeTheory](https://www.wolframcloud.com/obj/wolframinstitute/TypeTheory) environment exactly and written with every application explicit (`@f a b`) and every universe level given, so Lean fills in nothing.
- A constant that came from Lean, through [LeanToTypeTheory](), keeps its Lean name and is not declared again.
- TypeTheory's prelude constants that Lean has in `Init` are written as Lean's: `NonNegativeIntegers` is `Nat`, `Equal` is `Eq`, `And` is `And`, `Equivalent` is `Iff`, `Booleans` is `Bool`, the list type `{A}` is `List A`, `CartesianProductType` is `Prod` and `DisjointUnionType` is `Sum`, and their constructors and recursors likewise (the empty list `{}` is `List.nil` and `Prepend` is `List.cons`); the Booleans' constants `"true"`, `"false"`, `"not"`, `"and"` and `"or"` are `Bool.true`, `Bool.false`, `Bool.not`, `Bool.and` and `Bool.or`, with the same definitions. `Plus`, `Times`, `Power` and `Subtract` become `Nat.add`, `Nat.mul`, `Nat.pow` and `Nat.sub`, which compute the same on constructors, so a proof that does not depend on how they are defined checks in Lean too, and Lean's kernel computes them on large literals at once.
- The prelude's axioms are Lean's: `"propositionalExtensionality"` is `propext`, `"functionExtensionality"` is `funext` and `"choice"` is `Classical.choice`, so a classical proof depends on Lean's own axioms and declares none.
- TypeTheory names its constructors, theorems and axioms by strings, such as `"equalityReflexivity"`. When writing tactics, LeanLink uses Lean's `congrArg` for the prelude theorem `"equalityCongruence"`. The explicit term form declares `TypeTheory.equalityCongruence` with its proof.
- Every other constant is declared under the namespace `TypeTheory`, as an `axiom`, a `noncomputable def`, a `theorem` or an `inductive`, and an opaque definition, declared with `"Opaque" -> True`, as a `noncomputable opaque`; a block of mutually inductive types is written as Lean's `mutual` block.
- Compiling the source with [LeanImportString]() has Lean's kernel check every declaration, independently of TypeTheory's.
- Lean's kernel follows the calculus of inductive constructions, the rules of TypeTheory's prelude. An environment whose rules have no Prop, such as TypeTheory's HoTT environment, or that has rewrite rules other than the quotient rules [LeanToTypeTheory]() adds, which are Lean's own, gives `Failure["UnsupportedRules", ...]`.
- With `"ProofStyle" -> "Tactics"`, each requested theorem must have a recorded proof. Dependencies without recorded tactics can use their proof terms. [LeanTacticsToTypeTheory]() translates a supported Lean proof in the other direction.
- For a proof authored in TypeTheory, LeanLink reruns the recorded tactics with the theorem absent. LeanLink follows goal identifiers through nested cases, local proofs and separate inductions. A constructor's fields and induction hypotheses become names on its `case` line. For more general scripts, LeanLink writes local proofs for the individual goal assignments, each labelled with its TypeTheory step.
- For a proof built by applying [LeanTactic]() to a TypeTheory goal, keep the commands if you want to reissue the exact script later. In a fresh kernel LeanLink can write checked local proofs from the recorded goal assignments. For `native_decide` and `decide +native` it also checks that the new computation assumptions have the saved types. A `bv_decide` step assumes the check of a solver certificate, which only the original command gives again. Without that command the export gives `Failure["LeanTacticCertificate", ...]`. It never executes a tactic string from a saved proof.
- For a proof imported by [LeanTacticReplay](), the result preserves the original Lean script, including the module prefix that supplies its imports, variables and notation. Give the original live Lean environment with `"LeanEnvironment"` after opening a saved TypeTheory environment. LeanLink repeats the replay and compares the recorded tactics and declarations before compiling the result. Select theorems from the same source module and replay method together.
- LeanLink replays the tactics in TypeTheory and compiles the result in Lean. It checks every generated theorem for `sorryAx` and asks Lean's kernel to replay the declaring module. A missing script, unsupported tactic or rejected proof gives a [Failure]().
- Before a tactic export is returned, Lean checks the generated theorem at its original universe parameters against a second, fully explicit rendering of the TypeTheory proposition. The Lean proof may use only the assumptions of the TypeTheory proof, including those reached through an earlier theorem. A proof of another proposition under the right name, or one that adds an axiom, gives `Failure["LeanTacticExportCheck", ...]`, although Lean alone accepts both.

| Option | Default | Effect |
|---|---|---|
| <code>"ProofStyle"</code> | <code>"Terms"</code> | Use <code>"Tactics"</code> to render and verify supported recorded proofs. |
| <code>"LeanEnvironment"</code> | <code>None</code> | Give a [LeanEnvironment]() whose imports the tactic-style recheck uses. |

## Basic Examples

Prove `0 + n == n` by induction in TypeTheory.

```wl
proof = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], {
    TypeTheoryTactic["Introduce", n],
    TypeTheoryTactic["Induction", n],
    TypeTheoryTactic["Reflexivity"],
    TypeTheoryTactic["Introduce", k, ih],
    TypeTheoryTactic["Exact", "equalityCongruence"["successor", ih]]
}]
```

<!-- => Proof complete -->

Add the completed proof to the prelude as a theorem. TypeTheory keeps the five tactics with it.

```wl
proved = TypeTheoryEnvironment[{TypeTheoryTheorem[ZeroLeftIdentity, proof]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

Write the proof in Lean's tactic language. The two names introduced in the induction step become the binders of `case succ`.

```wl
source = TypeTheoryToLean[proved, ZeroLeftIdentity, "ProofStyle" -> "Tactics"]
```

<!-- => "…theorem TypeTheory.ZeroLeftIdentity : ((n : @Nat) -> (@Eq.{1} @Nat (@Nat.add (0 : Nat) n) n)) := by\n  intro n\n  induction n\n  case zero =>\n    rfl\n  case succ k ih =>\n    exact (congrArg Nat.succ ih)\n" -->

Load the checked source to inspect the Lean theorem.

```wl
leanEnv = LeanImportString[source]
```

<!-- => LeanEnvironment summary box: 1 constant -->

Lean reports the original statement and an empty list of axioms.

```wl
theorem = leanEnv["TypeTheory.ZeroLeftIdentity"];
{theorem["TypeForm"], theorem["Axioms"]}
```

<!-- => {"∀ (n : Nat), Nat.add 0 n = n", {}} -->

Start again with just the goal. [LeanTacticsToTypeTheory]() reads the `by` proof from Lean and returns the steps after they close the goal.

```wl
goal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n]];
steps = LeanTacticsToTypeTheory[theorem, goal]
```

<!-- => {TypeTheoryTactic["Introduce", "n"], TypeTheoryTactic["Induction", "n"], TypeTheoryTactic["Reflexivity"], TypeTheoryTactic["Introduce", "k", "ih"], TypeTheoryTactic["Exact", "equalityCongruence"["successor", "ih"]]} -->

The default form still expresses induction with the recursor `Nat.rec`.

```wl
StringContainsQ[TypeTheoryToLean[proved, ZeroLeftIdentity], "@Nat.rec"]
```

<!-- => True -->

## Scope

A proof by cases can introduce the same name in two branches. Here each outer branch introduces a conjunction called `a`. Its two components occur in opposite orders.

```wl
splitProof = TypeTheoryProof[
    ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]},
        Implies[Or[And[p, q], And[q, p]], And[p, q]]],
    TypeTheoryEnvironment["Prelude"],
    {"Introduce"[p, q, h], "Cases"[h],
     "Introduce"[a], "Cases"[a], "Introduce"[hp, hq],
     "Constructor", "Exact"[hp], "Exact"[hq],
     "Introduce"[a], "Cases"[a], "Introduce"[hq, hp],
     "Constructor", "Exact"[hp], "Exact"[hq]}];
splitEnv = TypeTheoryEnvironment[{TypeTheoryTheorem[NestedCases, splitProof]}];
splitSource = TypeTheoryToLean[splitEnv, NestedCases, "ProofStyle" -> "Tactics"];
Last[StringSplit[splitSource, " := by\n"]]
```

<!-- => "  intro p q h\n  cases h\n  case inl a =>\n    cases a\n    case intro hp hq =>\n      constructor\n      exact hp\n      exact hq\n  case inr a =>\n    cases a\n    case intro hq hp =>\n      constructor\n      exact hp\n      exact hq\n" -->

---

A Lean theorem, compiled from source:

```wl
lean = LeanImportString["theorem probe (n : Nat) : 0 + n = n := Nat.zero_add n"]
```

<!-- => LeanEnvironment summary box: 1 constant -->

Lean's `Eq.symm`, imported into TypeTheory:

```wl
imported = LeanToTypeTheory[lean, "Eq.symm"]
```

<!-- => TypeTheoryEnvironment summary box: 5 constants -->

A constant imported from Lean keeps its name, so an imported environment exports nothing again:

```wl
TypeTheoryToLean[imported, "Eq.symm"]
```

<!-- => "-- Generated by LeanLink's TypeTheoryToLean: TypeTheory declarations, for Lean's kernel to check.\n" -->

---

The prelude proves the excluded middle from its axioms, which are Lean's, so Lean checks the proof with its own axioms:

```wl
classical = LeanImportString[TypeTheoryToLean[TypeTheoryEnvironment["Prelude"], "excludedMiddle"]]
```

<!-- => LeanEnvironment summary box: 6 constants -->

The theorem, as Lean states it:

```wl
classical["TypeTheory.excludedMiddle"]["TypeForm"]
```

<!-- => "∀ (p : Prop), p ∨ ¬p" -->

## Possible Issues

A constant the environment does not declare:

```wl
TypeTheoryToLean[TypeTheoryEnvironment[{TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]]}], NotAConstant]
```

<!-- => Failure["UnknownConstant", ...] -->

---

Lean's kernel does not follow the rules of TypeTheory's HoTT environment, which have no Prop:

```wl
TypeTheoryToLean[TypeTheoryEnvironment["HomotopyTypeTheory"], "universeNotSet"]
```

<!-- => Failure["UnsupportedRules", ...] -->
