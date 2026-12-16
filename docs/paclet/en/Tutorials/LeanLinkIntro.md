---
Template: TechNote
Name: LeanLinkIntro
Title: 1. Getting Started with LeanLink
Context: Wolfram`LeanLink`
ContextPath: [WolframInstitute`TypeTheory`]
Paclet: Wolfram/LeanLink
URI: Wolfram/LeanLink/tutorial/LeanLinkIntro
Keywords: [Lean, LeanLink, getting started, import, proof, tactic, ProofToLean, TypeTheory, LeanTacticsToTypeTheory]
RelatedGuides: [LeanLink]
RelatedTutorials: [TacticProofs, ExploringMathlib, ImportGraph]
---

LeanLink embeds the [Lean 4](https://lean-lang.org/) theorem prover in the Wolfram Language. This tutorial loads a small bundled environment, inspects Lean types and proof terms, runs interactive tactic proofs, and round-trips proofs between the two systems. One environment is imported up front and reused throughout.

## Importing a Lean Environment

[LeanImport]() loads the constants of a compiled Lean module or `.lean` file into a [LeanEnvironment](). Here we load the example file bundled with the paclet:

```wl
env = LeanImport[PacletObject["Wolfram/LeanLink"]["AssetLocation", "Examples"]]
```

<!-- => LeanEnvironment summary box: 32 constants -->

It holds a handful of definitions and proofs:

```wl
Keys[env]
```

<!-- => {"Vec.head", "id_proof", "add_zero_term", "fin_example", "add_comm_proof", "contrapositive", ...} -->

## Inspecting Types and Terms

Index the environment by name to get a [LeanTerm](). Its `"TypeForm"` is the proposition it proves (or the type it inhabits), pretty-printed as Lean source:

```wl
env["id_proof"]["TypeForm"]
```

<!-- => "∀ (P : Prop), P → P" -->

The `"TermForm"` is the proof term itself:

```wl
env["id_proof"]["TermForm"]
```

<!-- => "fun x hp => hp" -->

Behind the pretty-print is a symbolic expression tree, built from the CIC heads [LeanForall](), [LeanApp](), [LeanConst](), [LeanSort](), and friends. The `"Type"` property returns it:

```wl
env["id_proof"]["Type"]
```

<!-- => LeanForall["P", LeanSort[LeanLevelZero[]], LeanForall[...], "default"] (renders in Lean notation) -->

A dependent type from the same file - the head of a length-indexed vector:

```wl
env["Vec.head"]["TypeForm"]
```

<!-- => "{α : Type} → {n : Nat} → Vec α (n + 1) → α" -->

## Expression Graphs

Every expression is a tree, and `"ExprGraph"` draws it as a [Graph]():

```wl
env["modus_ponens"]["ExprGraph"]
```

<!-- => Graph of the modus_ponens type/term tree -->

## Constructing Expressions

You can build a Lean expression from the CIC heads and bind it to an environment for type-checking with <code>[LeanTerm]()[*expr*, *env*]</code>. Applying `Nat.succ` to a literal:

```wl
t = LeanTerm[LeanApp[LeanConst["Nat.succ"], LeanLitNat[42]], env]
```

<!-- => LeanTerm summary box -->

Its type, as Lean writes it:

```wl
t["TypeForm"]
```

<!-- => "Nat" -->

A [LeanForall]() builds a function type; as a term, its own type is a universe:

```wl
LeanTerm[LeanForall["n", LeanConst["Nat"], LeanConst["Nat"], "default"], env]["TypeForm"]
```

<!-- => "Type" -->

## Interactive Tactic Proofs

[LeanState]() opens a theorem as a goal; a [LeanTactic]() advances it. Take the identity $\forall P : \mathrm{Prop},\; P \to P$:

```wl
s0 = LeanState[env["id_proof"]]
```

<!-- => 1 goal: ⊢ ∀ (P : Prop), P → P -->

Introduce the proposition:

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

### Modus ponens: $P \to (P \to Q) \to Q$

A whole proof as one tactic sequence:

```wl
LeanTactic[{"intro P Q hP hPQ", "exact hPQ hP"}][LeanState[env["modus_ponens"]]]["Complete"]
```

<!-- => True -->

### Contrapositive: $(P \to Q) \to (\neg Q \to \neg P)$

```wl
LeanTactic[{"intro P Q hPQ hnQ hP", "apply hnQ", "exact hPQ hP"}][LeanState[env["contrapositive"]]]["Complete"]
```

<!-- => True -->

### And commutativity: $P \land Q \to Q \land P$

```wl
andComm = LeanState[env["and_comm_proof"]]
```

<!-- => 1 goal: ⊢ ∀ (P Q : Prop), P ∧ Q → Q ∧ P -->

`constructor` splits the conjunction goal into two:

```wl
split = LeanTactic["constructor"][LeanTactic["intro P Q h"][andComm]]
```

<!-- => 2 goals: P Q : Prop, h : P ∧ Q ⊢ Q, and the same context ⊢ P -->

Each goal has a case tag. We can solve the right branch first and return to the left branch.

```wl
#["Case"] & /@ split["Goals"]
```

<!-- => {"left", "right"} -->

```wl
finished = LeanTactic[{"case right => exact h.1", "exact h.2"}][split];
{finished["Complete"], finished["Axioms"]}
```

<!-- => {True, {}} -->

The successful commands include the introduction and the split. [LeanTacticReplay]() can check these commands against a fresh TypeTheory goal.

```wl
finished["Tactics"]
```

<!-- => {LeanTactic["intro P Q h"], LeanTactic["constructor"], LeanTactic["case right => exact h.1"], LeanTactic["exact h.2"]} -->

## Goal Properties

A [LeanState]() exposes its goal stack. Each goal is a [LeanGoal]() with a `"Target"` and a `"Context"`:

```wl
s0["Goals"][[1]]["Target"]
```

<!-- => "∀ (P : Prop), P → P" -->

Whether the proof is complete:

```wl
s0["Complete"]
```

<!-- => False -->

## The Environment

A [LeanEnvironment]() supports [Keys](), [Length](), and [Information](). The kind breakdown of our example file:

```wl
Information[env, "Kinds"]
```

<!-- => <|"theorem" -> 18, "def" -> 11, "constructor" -> 2, "inductive" -> 1|> -->

## Exporting to Lean Source

[LeanExportString]() writes a constant's type back as Lean source:

```wl
LeanExportString[env["id_proof"]]
```

<!-- => "∀ (P : Prop), P → P" -->

## Importing from a Source String

[LeanImportString]() compiles Lean source on the fly:

```wl
imported = LeanImportString["theorem myT : Nat.succ 0 = 1 := rfl"]
```

<!-- => LeanEnvironment summary box: 1 constant -->

The theorem's statement:

```wl
imported["myT"]["TypeForm"]
```

<!-- => "Nat.succ 0 = 1" -->

## Transpiling a Wolfram Proof

Suppose that `a == b` and `b == c`. [FindEquationalProof]() can prove `a == c` by substitution. [ProofToLean]() translates that inference into a Lean proof.

```wl
leanEnv = ProofToLean[FindEquationalProof[a == c, {a == b, b == c}]]
```

<!-- => LeanEnvironment summary box: 2 constants -->

The two declarations prove the substitution lemma and the final goal.

```wl
Keys[leanEnv]
```

<!-- => {"SL1", "FinalGoal"} -->

Compile the generated module and ask Lean's kernel to check the proofs.

```wl
compiledProof = LeanImportString[LeanExportString[leanEnv]];
MatchQ[compiledProof["FinalGoal"]["KernelCheck"], _Success]
```

<!-- => True -->

Inspect the source. Both equations are hypotheses of the theorem, so Lean has to derive the conclusion from them.

```wl
LeanExportString[leanEnv]
```

<!-- => Lean source with U, SL1 and FinalGoal. The equations Ax1 and Ax2 are hypotheses of each theorem. -->

To follow the proof back to the original graph, look up the inputs of the final step. They refer to rows of the proof object's `"ProofDataset"`.

```wl
Information[leanEnv, "ProofObjectLinks"]["FinalGoal"]["Inputs"]
```

<!-- => {{"Hypothesis", 1}, {"SubstitutionLemma", 1}} -->

## Importing from Mathlib

[LeanImport]() reads any built Lean project. Point `"ProjectDir"` at a built Lean project, such as the Mathlib that [InstallMathlib]() installs (gated so this page builds without Mathlib):

```wl
mathlibDir = MathlibInstallation[]["Directory"];
If[ MathlibInstallation[]["Status"] === "Ready",
    LeanImport["Mathlib.Algebra.Group.Basic",
        "ProjectDir" -> mathlibDir, "Filter" -> "mul_comm"]["mul_comm"]["TypeForm"],
    "Mathlib is not installed - see the Exploring Mathlib tutorial"
]
```

<!-- => "∀ {G : Type u_1} [inst : CommMagma G] (a b : G), a * b = b * a" -->

The [Exploring Mathlib](paclet:Wolfram/LeanLink/tutorial/ExploringMathlib) tutorial goes deeper into types, binders, and typeclasses.

## Structured Tactics

Tactics can also be built structurally, with Lean-native names and Wolfram-valued arguments:

```wl
LeanTactic["exact", LeanConst["h"]]
```

<!-- => exact h -->

Applied the same way as string tactics, here to the identity's goal again:

```wl
structured = LeanTactic["intro", {"P"}][s0]
```

<!-- => 1 goal: P : Prop ⊢ P → P -->

Then the hypothesis:

```wl
structured = LeanTactic["intro", {"h"}][structured]
```

<!-- => 1 goal: P : Prop, h : P ⊢ P -->

And close the goal with it:

```wl
LeanTactic["exact", LeanConst["h"]][structured]
```

<!-- => No goals -->

## Sharing a Tactic Proof with TypeTheory

The identity proof above used introductions and an exact step. With [WolframInstitute/TypeTheory](https://www.wolframcloud.com/obj/wolframinstitute/TypeTheory) installed, we can replay the same steps in its proof engine. Start with the statement alone and give [LeanTacticsToTypeTheory]() the Lean tactics.

```wl
identityGoal = TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[p, p]]];
identitySteps = LeanTacticsToTypeTheory[{"intro p h", "exact h"}, identityGoal]
```

<!-- => {TypeTheoryTactic["Introduce", "p", "h"], TypeTheoryTactic["Exact", "h"]} -->

Apply the returned steps in order. The completed proof records the tactics used to close the goal.

```wl
identityProof = Fold[Function[{state, step}, step[state]], identityGoal, identitySteps]
```

<!-- => Proof complete -->

Declare the theorem and ask [TypeTheoryToLean]() to write a `by` proof. LeanLink checks the generated source in Lean.

```wl
identities = TypeTheoryEnvironment[{TypeTheoryTheorem[IdentityProof, identityProof]}];
identitySource = TypeTheoryToLean[identities, IdentityProof, "ProofStyle" -> "Tactics"]
```

<!-- => "…theorem TypeTheory.IdentityProof … := by\n  intro p h\n  exact h\n" -->

Read the steps back from the Lean theorem's source and compare them with the original list. The [TypeTheoryToLean]() examples show how the same process handles induction.

```wl
identityLean = LeanImportString[identitySource];
LeanTacticsToTypeTheory[identityLean["TypeTheory.IdentityProof"], identityGoal] === identitySteps
```

<!-- => True -->

## Checking a Lean Induction in TypeTheory

For a proof by induction we can give [LeanTacticReplay]() the whole script, including case labels. Start in TypeTheory with the statement $0+n=n$.

```wl
zeroGoal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n],
    TypeTheoryEnvironment["Prelude"]];
```

Prove the successor case first. The induction hypothesis `ih` identifies $0+k$ with $k$. Applying the successor function to both sides gives the equality needed for $k+1$.

```wl
zeroScript = "by
  intro n
  induction n with
  | succ k ih => exact congrArg Nat.succ ih
  | zero => rfl";
zero = LeanTacticReplay[zeroGoal, zeroScript, "Name" -> "ZeroLeftIdentity"];
zero["Proof"]
```

<!-- => Proof complete -->

Lean generates separate goals for the two cases. The labels identify the goals even when the proof takes them out of order.

```wl
Cases[Lookup[zero["Steps"], "Case"], _String]
```

<!-- => {"succ", "zero"} -->

The theorem stores the checked tactic sequence. TypeTheory can check the steps even when a single Lean tactic performs several operations.

```wl
zeroEnv = zero["Environment"];
zeroEnv["ZeroLeftIdentity"]["Tactics"] === zero["Tactics"]
```

<!-- => True -->

Read the proof back as a Lean script. [TypeTheoryToLean]() verifies the saved steps against the original source and checks the theorem in Lean again.

```wl
zeroSource = TypeTheoryToLean[zeroEnv, "ZeroLeftIdentity", "ProofStyle" -> "Tactics"];
StringEndsQ[zeroSource, zeroScript <> "\n"]
```

<!-- => True -->

When saving the environment to a `.tte` file, keep `zeroSource` as well. After reopening the archive in a fresh kernel, pass `"LeanEnvironment" -> LeanImportString[zeroSource]` to [TypeTheoryToLean]() to authorize the original script for rechecking.
