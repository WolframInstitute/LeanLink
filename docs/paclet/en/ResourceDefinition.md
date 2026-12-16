---
Template: Paclet
ResourceType: Paclet
Name: Wolfram/LeanLink
Context: Wolfram`LeanLink`
Paclet: Wolfram/LeanLink
Description: Native link between Wolfram Language and Lean 4
ContributedBy: Nik Murzin
Keywords: [Lean, Lean 4, theorem prover, proof, theorem, tactic, term, Mathlib, dependent types, type theory, LibraryLink, ProofObject, interactive proof, formal mathematics]
MainGuide: Documentation/English/Guides/LeanLink.nb
License: MIT
WolframVersion: 14.0+
Categories: [External Interfaces & Connections, Higher Mathematical Computation, Graphs & Networks]
Disclosures: [WLSystemSymbols]
Sources: ["Leonardo de Moura, Sebastian Ullrich, *The Lean 4 Theorem Prover and Programming Language*, CADE 28, 2021"]
SourceControlURL: https://github.com/WolframInstitute/LeanLink
RelatedResources: [MetamathImport]
Links: ["[Lean 4 (lean-lang.org)](https://lean-lang.org/)", "[leanprover/lean4 (GitHub)](https://github.com/leanprover/lean4)", "[Mathlib4 (GitHub)](https://github.com/leanprover-community/mathlib4)"]
---

## Details & Options

- LeanLink is a high-performance **native bridge** between the Wolfram Language and the [Lean 4](https://lean-lang.org/) theorem prover. It embeds the Lean runtime directly through a compiled [LibraryLink]() shim - there is no subprocess per call and no text-protocol round-trip for the core API.
- A loaded environment is a [LeanEnvironment](), a typed wrapper over <code>[Association]()[name -> [LeanTerm](), …]</code>. [LeanImport]() loads constants from a compiled Lean module (Mathlib included); [LeanImportString]() compiles a Lean source string on the fly.
- Every Lean expression is a symbolic tree built from a small set of CIC heads - [LeanConst](), [LeanApp](), [LeanForall](), [LeanLam](), [LeanBVar](), [LeanSort](), [LeanLitNat](), ... - each carrying box formatting so it displays in Lean-source notation.
- A [LeanTerm]() exposes `"Type"` / `"Term"` (expression trees), `"TypeForm"` / `"TermForm"` (pretty-printed source), `"Parameters"` (the unfolded binder chain), and `"ExprGraph"` / `"CallGraph"` (native [Graph]() visualizations).
- [LeanState]() and [LeanTactic]() drive **interactive tactic proofs** step by step; [ProofToLean]() transpiles a Wolfram [ProofObject]() into a checkable [LeanEnvironment](); [LeanCompile]() and [LeanToFunction]() lower a Lean definition to a [FunctionCompile]() function.
- [LeanTacticReplay]() checks the typed steps of a Lean tactic proof or the derived equations of a [ProofObject]() in TypeTheory. The result links assignments to the tactics that produced them and equations to the inferences in the original proof. Lean also creates intermediate goals that have no separate command in the source.
- [LeanToTypeTheory]() imports a Lean constant, with everything it depends on, into the Wolfram Language proof engine [TypeTheory](https://www.wolframcloud.com/obj/wolframinstitute/TypeTheory), whose own kernel checks it again; [TypeTheoryToLean]() writes a TypeTheory proof as Lean source for Lean's kernel. The bridge loads the paclet `WolframInstitute/TypeTheory` on first use.
- The serialization backend is a compact binary (WXF) format, so goal states and expression trees cross the boundary without a parsing pass.

## Usage

Load modules with [LeanImport]() or give [LeanImportString]() a Lean source string. Look up a declaration in the resulting [LeanEnvironment]() to inspect its type, expression, source and axioms as properties of a [LeanTerm](). [LeanExport]() and [LeanExportString]() write Lean source.

Start an interactive proof with [LeanState]() and apply a [LeanTactic](). [LeanGoal]() shows the remaining hypotheses and targets. [LeanTacticReplay]() checks the typed steps of a complete proof in TypeTheory. To try your own proof of a library theorem, use [LeanToTypeTheory]() with <code>"ProofStyle" -> "Goal"</code>. Use [TypeTheoryToLean]() with <code>"ProofStyle" -> "Tactics"</code> to check recorded tactics in Lean.

Build Lean expressions with [LeanConst](), [LeanApp](), [LeanForall](), [LeanLam](), [LeanLet](), [LeanBVar](), [LeanFVar](), [LeanSort](), [LeanLitNat](), [LeanLitStr]() and [LeanProj](). Use [LeanLevelZero](), [LeanLevelSucc]() and [LeanLevelMax]() to specify universe levels. [LeanCompile]() and [LeanToFunction]() compile definitions to native code. [LeanExprGraph](), [LeanCallGraph]() and [LeanListTheorems]() query a project.

## Basic Examples

Load the bundled example environment:

```wl
env = LeanImport[PacletObject["Wolfram/LeanLink"]["AssetLocation", "Examples"]]
```

<!-- => LeanEnvironment summary box: 32 constants -->

---

The example environment bundled with the paclet:

```wl
env = LeanImport[PacletObject["Wolfram/LeanLink"]["AssetLocation", "Examples"]]
```

<!-- => LeanEnvironment summary box: 32 constants -->

How many constants:

```wl
Length[env]
```

<!-- => 32 -->

Of what kinds:

```wl
Information[env, "Kinds"]
```

<!-- => <|"theorem" -> 18, "def" -> 11, "constructor" -> 2, "inductive" -> 1|> -->

---

The example environment bundled with the paclet:

```wl
env = LeanImport[PacletObject["Wolfram/LeanLink"]["AssetLocation", "Examples"]]
```

<!-- => LeanEnvironment summary box: 32 constants -->

A single constant is a [LeanTerm]() summary box:

```wl
env["id_proof"]
```

<!-- => LeanTerm summary box: Name id_proof, Kind theorem -->

Its type, pretty-printed as Lean source - the proposition it proves:

```wl
env["id_proof"]["TypeForm"]
```

<!-- => "∀ (P : Prop), P → P" -->

And the proof term:

```wl
env["id_proof"]["TermForm"]
```

<!-- => "fun x hp => hp" -->

---

The example environment bundled with the paclet:

```wl
env = LeanImport[PacletObject["Wolfram/LeanLink"]["AssetLocation", "Examples"]]
```

<!-- => LeanEnvironment summary box: 32 constants -->

Every expression is a tree; `"ExprGraph"` draws it:

```wl
env["id_proof"]["ExprGraph"]
```

<!-- => Graph (6 vertices) of the type/term expression tree -->

`"CallGraph"` shows which constants a proof depends on:

```wl
env["or_comm_proof"]["CallGraph"]
```

<!-- => Graph: or_comm_proof -> {Or, Or.elim, Or.inl, Or.inr} -->

## Scope

Import from Mathlib by pointing `"ProjectDir"` at the Mathlib that [InstallMathlib]() installed (gated so the page still builds without one):

```wl
mathlibDir = MathlibInstallation[]["Directory"];
If[ MathlibInstallation[]["Status"] === "Ready",
    mulComm = LeanImport["Mathlib.Algebra.Group.Basic",
        "ProjectDir" -> mathlibDir, "Filter" -> "mul_comm"];
    mulComm["mul_comm"]["TypeForm"],
    "Mathlib is not installed - run InstallMathlib[]"
]
```

<!-- => "∀ {G : Type u_1} [inst : CommMagma G] (a b : G), a * b = b * a" -->

---

The example environment bundled with the paclet:

```wl
env = LeanImport[PacletObject["Wolfram/LeanLink"]["AssetLocation", "Examples"]]
```

<!-- => LeanEnvironment summary box: 32 constants -->

The `"Parameters"` property unfolds a theorem's binder chain - explicit, implicit, and instance arguments - as a [Dataset]():

```wl
env["modus_ponens"]["Parameters"] // Dataset
```

<!-- => Dataset of 4 rows: P, Q (Prop, explicit), the hypotheses -->

## Applications

The example environment bundled with the paclet:

```wl
env = LeanImport[PacletObject["Wolfram/LeanLink"]["AssetLocation", "Examples"]]
```

<!-- => LeanEnvironment summary box: 32 constants -->

Open any theorem as a proof goal and step through it with tactics:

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

---

Transpile a Wolfram [ProofObject]() into a checkable Lean environment:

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

---

A Lean definition, compiled from source:

```wl
addEnv = LeanImportString["def myAdd (x y : Nat) : Nat := x + y"]
```

<!-- => LeanEnvironment summary box: 1 constant -->

Lower a (non-dependent) Lean definition to native code via [FunctionCompile]():

```wl
cf = LeanCompile[addEnv["myAdd"]]
```

<!-- => CompiledCodeFunction summary box: Type {Integer64, Integer64} → Integer64 -->

Run it:

```wl
cf[3, 4]
```

<!-- => 7 -->

## Properties and Relations

[LeanImportString]() round-trips with [LeanExportString](). Import a source string:

```wl
imported = LeanImportString["theorem myT : Nat.succ 0 = 1 := rfl"]
```

<!-- => LeanEnvironment summary box: 1 constant -->

Query it:

```wl
imported["myT"]["TypeForm"]
```

<!-- => "Nat.succ 0 = 1" -->

And export it back to Lean source:

```wl
LeanExportString[imported]
```

<!-- => "theorem myT : (@Nat.succ (@OfNat.ofNat Nat (nat_lit 0) (@instOfNatNat (nat_lit 0)))) = (@OfNat.ofNat Nat (nat_lit 1) (@instOfNatNat (nat_lit 1))) := sorry" -->

[ProofToLean]() complements [MetamathImport]() - both bring an external formal-proof corpus into the Wolfram Language; LeanLink targets Lean 4 / Mathlib and additionally drives the prover interactively.

## Possible Issues

- The native bridge needs the platform shim under `LeanLink/LibraryResources/` **and** the Lean toolchain it was built against (`leanprover/lean4:v4.36.0`) installed via [elan](https://github.com/leanprover/elan): the ~190 MB Lean runtime is not bundled, so on first use LeanLink copies the shim into the user's cache ([$CacheBaseDirectory]()) and links `libleanshared` from that toolchain next to the copy. It writes nothing into the paclet's own folder, which can be read-only or shared. Install it with `InstallLeanToolchain[]`, or with `elan toolchain install leanprover/lean4:v4.36.0` in a shell. Mathlib import and the out-of-process graph functions ([LeanExprGraph](), [LeanCallGraph]()) additionally need `lake` on `PATH` and a **built** project - `LeanImport` of an unbuilt module returns an empty environment.
- A type shown in isolation can print an unresolved bound variable as `#0` / `#1`; the full-theorem `"TypeForm"` resolves binder names.

## Neat Examples

The type of a Mathlib theorem, drawn as its expression tree (gated on a built checkout):

```wl
If[ MathlibInstallation[]["Status"] === "Ready",
    LeanImport["Mathlib.Basic.Logic.Basic",
        "ProjectDir" -> MathlibInstallation[]["Directory"],
        "Filter" -> "And.comm"]["And.comm"]["ExprGraph"],
    "Mathlib is not installed"
]
```

<!-- => Graph of the And.comm type tree (or a string if Mathlib is absent) -->

## Hero Image

The LeanLink banner - the spikey universal quantifier - loaded from the paclet's bundled asset.

```wl
Import[FileNameJoin[{PacletObject["Wolfram/LeanLink"]["Location"],
    "Assets", "leanlink_spikey_forall_1774968021189.png"}]]
```

## Author Notes

LeanLink's native bridge, kernel package, pretty-printer, and proof engine were written by Nik Murzin (Wolfram Institute). These documentation pages were drafted with Anthropic's [Claude](https://www.anthropic.com/claude) against the live paclet and reviewed by the author; AI-assisted authorship of the docs is disclosed here so a reader can weigh the source appropriately.
