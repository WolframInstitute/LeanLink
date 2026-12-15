# One induction proof in TypeTheory and Lean

Prove $0+n=n$ by induction, send the five steps to Lean, and recover the tactics from the Lean theorem's source. Both kernels check a proof of the same statement.

## Setup

Start a fresh kernel. This example needs a version of LeanLink with tactic translation, the matching Lean toolchain and WolframInstitute/TypeTheory. If a LeanLink folder sits beside this notebook, load that copy for this kernel.

```wolfram
preview = FileNameJoin[{If[$FrontEnd === Null, Directory[], NotebookDirectory[]], "LeanLink"}];
If[FileExistsQ[FileNameJoin[{preview, "PacletInfo.wl"}]], PacletDirectoryLoad[preview]];
Needs["Wolfram`LeanLink`"];
Needs["WolframInstitute`TypeTheory`"];
```

## Prove the identity in TypeTheory

Induction produces two goals. The base case reduces to $0=0$. In the successor case, applying the successor function to both sides of the induction hypothesis gives the desired equality.

```wolfram
proof = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], {
    TypeTheoryTactic["Introduce", n],
    TypeTheoryTactic["Induction", n],
    TypeTheoryTactic["Reflexivity"],
    TypeTheoryTactic["Introduce", k, ih],
    TypeTheoryTactic["Exact", "equalityCongruence"["successor", ih]]
}]
```

Name the theorem. The environment stores the tactics along with the completed proof.

```wolfram
proved = TypeTheoryEnvironment[{TypeTheoryTheorem[ZeroLeftIdentity, proof]}];
proved[ZeroLeftIdentity]["Tactics"] === proof["Tactics"]
```

## Read the Lean proof

Ask for a `by` proof. LeanLink replays the recorded steps and has Lean check the generated theorem. In `case succ k ih`, Lean binds the predecessor and the induction hypothesis as the case opens.

```wolfram
source = TypeTheoryToLean[proved, ZeroLeftIdentity, "ProofStyle" -> "Tactics"]
```

Load the generated source. Lean reports the statement and the axioms its proof depends on. Here the list is empty.

```wolfram
lean = LeanImportString[source];
theorem = lean["TypeTheory.ZeroLeftIdentity"];
{theorem["TypeForm"], theorem["Axioms"]}
```

## Replay the source in a fresh proof

Start from the prelude alone. It does not contain our theorem.

```wolfram
prelude = TypeTheoryEnvironment["Prelude"];
KeyExistsQ[prelude, ZeroLeftIdentity]
```

Read the `by` block from the Lean declaration. The returned list contains the tactics that close the goal. The successor case binds `k` and `ih` with one `"Introduce"` step.

```wolfram
goal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], prelude];
steps = LeanTacticsToTypeTheory[theorem, goal]
```

Count the goals before the proof and after each step. Induction opens two, reflexivity closes the first, and the final exact step closes the second.

```wolfram
states = FoldList[Function[{state, step}, step[state]], goal, steps];
Length[#["Goals"]]& /@ states
```

Declare the theorem from the reconstructed proof. Check the stored script and the type of the theorem applied to 7.

```wolfram
fresh = TypeTheoryEnvironment[prelude, {TypeTheoryTheorem[ZeroLeftIdentity, Last[states]]}];
{fresh[ZeroLeftIdentity]["Tactics"] === steps,
 MatchQ[TypeTheoryCheck[TypeTheoryTerm[ZeroLeftIdentity[7], fresh], TypeTheoryTerm[0 + 7 == 7]], _Success]}
```

### Explicit proof terms

Omitting the option gives the explicit proof term. Look for the recursor in that form and the induction tactic in the script.

```wolfram
terms = TypeTheoryToLean[proved, ZeroLeftIdentity];
{StringContainsQ[terms, "@Nat.rec"], StringContainsQ[source, "induction n"]}
```

Release the Lean environment after inspecting its source.

```wolfram
LeanFreeEnvironment[lean];
```
