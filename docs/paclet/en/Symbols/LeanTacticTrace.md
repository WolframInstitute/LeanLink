---
Template: Symbol
Name: LeanTacticTrace
Context: Wolfram`LeanLink`
ContextPath: [WolframInstitute`TypeTheory`]
Paclet: Wolfram/LeanLink
URI: Wolfram/LeanLink/ref/LeanTacticTrace
Keywords: [Lean, elaboration, tactic, trace, InfoTree, TypeTheory, recorded proof, ProofObject]
SeeAlso: [LeanTacticReplay, LeanTactic, LeanTacticsToTypeTheory, LeanImport]
RelatedGuides: [LeanLink]
RelatedTutorials: [TacticProofs]
---

## Usage

<code>[LeanTacticTrace]()[[File]()[*source*], *module*, [File]()[*output*]]</code> elaborates a Lean module from source and returns the new file containing its tactic trace.

<code>[LeanTacticTrace]()[[File]()[*source*], *module*, [File]()[*output*], "Theorems" -> *names*]</code> records the goal assignments of the named theorems.

<code>[LeanTacticTrace]()[*proof*]</code> lists the recorded TypeTheory actions and any Lean commands saved with a `TypeTheoryProof`.

<code>[LeanTacticTrace]()[*env*, *name*]</code> reads the tactic record of theorem *name* in a `TypeTheoryEnvironment`.

## Details & Options

- You can inspect a proof or theorem without starting Lean. `"ActionNames"` lists the TypeTheory tactics in order. `"Steps"` links recorded goal assignments to the tactics, with one-based `"TacticIndex"` values.
- For a theorem checked by [LeanTacticReplay](), `"Source"` is the Lean declaration. `"Span"` is its byte range in the original module. For an equational proof, `"ProofObject"` identifies the inference and its premises. `"InputProof"` on the final theorem holds the original proof object.
- For interactive proofs, `"Commands"` groups recorded actions by the Lean command that produced them. A single command can solve several goals. A TypeTheory tactic such as `"Reflexivity"` can also occur between Lean commands.
- On versions of TypeTheory that record an `"Origin"` on `"Focus"`, `"Commands"` can include goal selectors and successful checks such as `guard_target`. These commands can leave every goal unassigned. On earlier versions their source can be missing, particularly for goals that depend on each other.
- The reader reports the metadata stored with a proof. It checks recorded ranges and indices and keeps tactic arguments held. The `"Named"` tactics of a replay with `"NamedTactics" -> True` are given as they were recorded, without checking them again. For a saved file, use `TypeTheoryEnvironment[File[path], "Check" -> True]` to verify its declarations.

- Give the module's qualified Lean name, such as `Mathlib.Data.Nat.Init`, and an output path whose parent directory exists.
- Lean elaborates the source with the installed toolchain and the module's built dependencies. The trace is UTF-8 NDJSON with a schema header, one record per `TacticInfo` in tree traversal order, and a final record with the tactic count.
- A tactic record carries the enclosing command range, declaration and theorem names when known, syntax kind, elaborator, and parent tactic ID. Spans are zero-based, half-open UTF-8 byte offsets. The `syntaxOrigin` field distinguishes original syntax, synthetic syntax, and missing source locations.
- Before and after goals preserve order and use their respective metavariable contexts. IDs link the recorded goal assignments, including fresh metavariables introduced by a tactic. For `exact`, `apply`, individual rewrite rules, `simp`, `simp_all`, and `simpa`, `resolvedTerm` carries the Lean assignment as rendered text and hexadecimal shared-expression WXF, with its referenced constants, local binders, and metavariables, when available.
- The `rewriteRule` field includes the lemma's source span and rewrite direction. When Lean transports the rewritten goal through `congrArg` and leaves a recorded continuation goal, `rewriteRule.equality` provides the elaborated equality proof in the source lemma's orientation, with the same WXF and reference fields. Other assignment shapes give `null` for the equality.
- For recognized simplification assignments, `simpEvidence` gives the transport constant, the relation proof it used, and the continuation goal ID when recorded. The proof and its leaves carry WXF and expression references. Leaf `proofArguments` are zero-based argument positions in the leaf's application, including proof arguments already supplied for conditional rules. The leaves follow the structure of the final proof, with repeated expressions listed once. Congruences under binders can remain as a single leaf. Other assignment shapes give `null` for `simpEvidence`.
- For `induction`, `cases`, `fun_induction`, and `fun_cases`, the `elimination` record contains the original goal and the recorded branch-entry goals. For inline alternatives, `resolvedTerm` leaves the branch proofs open. The `metavariableLinks` field connects metavariables in that term to the corresponding branch goal IDs through Lean's assignments. A delayed metavariable can connect to several goals.
- The elimination snapshots and the before and after goals linked by `simpEvidence.continuation` add `targetWXFHex` to goals and `typeWXFHex` and `valueWXFHex` to locals. These fields encode shared Lean expressions alongside the displayed text. The value is `null` for a local without a let binding.
- The trace includes composite wrappers and generated tactic nodes. Mathlib's `simp_rw` can carry simplification evidence on its generated `simp` children.
- With `"Theorems"` set, the file has one proof record per selected theorem with tactic information. The record includes the statement, events, assignment graph, local contexts and source ranges. A goal identifier links each new obligation to its assignment. Goal and local identifiers in these records are numbered in order of first appearance within each theorem. Match them within that record. A record with an `error` field reports an incomplete capture.
- In proof records, `steps` lists the assignments that contribute to the proof. A macro or solver step can include an `expansion` list of generated event identifiers. Use those identifiers to inspect internal checks in `events`. If a tactic helped elaborate the theorem statement, `signatureEvents` records it separately from the proof. For example, `linarith` may run the same arithmetic check more than once. An event count can include several wrappers for a single assignment.
- Recording a trace elaborates source code. Use trusted Lean modules. [LeanTacticReplay]() independently checks the recorded steps in TypeTheory and can compare a supplied trace with a fresh capture.

| Option | Default | Effect |
|---|---|---|
| <code>"ProjectDir"</code> | <code>Automatic</code> | The Lake project used to resolve built imports. The default uses the project containing the source. |
| <code>"ModuleSetup"</code> | <code>None</code> | A [File]() containing Lean's module setup JSON, with the original build's imports and options. |
| <code>"Theorems"</code> | <code>None</code> | Give a theorem name, a list of names or [All]() for proof records. [None]() records individual tactic events. |

## Basic Examples

Inspect the TypeTheory tactics in a proof made entirely in the Wolfram Language.

```wl
proof = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n == n],
    {TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Reflexivity"]}];
LeanTacticTrace[proof]["ActionNames"]
```

<!-- => {"Introduce", "Reflexivity"} -->

Use Lean to prove a theorem and TypeTheory to check its steps. Release the Lean environment after the check.

```wl
lean = LeanImportString["theorem zeroAddTrace (n : Nat) : 0 + n = n := by rw [Nat.zero_add]"];
result = WithCleanup[LeanTacticReplay[lean, "zeroAddTrace"], LeanFreeEnvironment[lean]];
```

Read the original declaration from the TypeTheory environment.

```wl
trace = LeanTacticTrace[result["Environment"], "zeroAddTrace"];
trace["Source"]
```

<!-- => theorem zeroAddTrace (n : Nat) : 0 + n = n := by rw [Nat.zero_add] -->

Find the rewrite rule in the recorded source ranges.

```wl
AnyTrue[trace["Steps"], StringContainsQ[#["Source"], "Nat.zero_add"]&]
```

<!-- => True -->
