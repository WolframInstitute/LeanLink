---
Template: Symbol
Name: LeanTacticTrace
Context: Wolfram`LeanLink`
Paclet: Wolfram/LeanLink
URI: Wolfram/LeanLink/ref/LeanTacticTrace
Keywords: [Lean, elaboration, tactic, trace, InfoTree]
SeeAlso: [LeanTactic, LeanTacticsToTypeTheory, LeanImport]
RelatedGuides: [LeanLink]
---

## Usage

<code>[LeanTacticTrace]()[[File]()[*source*], *module*, [File]()[*output*]]</code> elaborates a Lean module from source and returns the new file containing its tactic trace.

## Details & Options

- Give the module's qualified Lean name, such as `Mathlib.Data.Nat.Init`, and an output path whose parent directory exists.
- Lean elaborates the source with the installed toolchain and the module's built dependencies. The trace is UTF-8 NDJSON with a schema header, one record per `TacticInfo` in tree traversal order, and a final record with the tactic count.
- A tactic record carries the enclosing command range, declaration and theorem names when known, syntax kind, elaborator, and parent tactic ID. Spans are zero-based, half-open UTF-8 byte offsets. The `syntaxOrigin` field distinguishes original syntax, synthetic syntax, and missing source locations.
- Before and after goals preserve order and use their respective metavariable contexts. IDs link the recorded goal assignments, including fresh metavariables introduced by a tactic. For `exact`, `apply`, individual rewrite rules, `simp`, `simp_all`, and `simpa`, `resolvedTerm` carries the Lean assignment as rendered text and hexadecimal shared-expression WXF, with its referenced constants, local binders, and metavariables, when available.
- The `rewriteRule` field includes the lemma's source span and rewrite direction. When Lean transports the rewritten goal through `congrArg` and leaves a recorded continuation goal, `rewriteRule.equality` provides the elaborated equality proof in the source lemma's orientation, with the same WXF and reference fields. Other assignment shapes give `null` for the equality.
- For recognized simplification assignments, `simpEvidence` gives the transport constant, the relation proof it used, and the continuation goal ID when recorded. The proof and its leaves carry WXF and expression references. Leaf `proofArguments` are zero-based argument positions in the leaf's application, including proof arguments already supplied for conditional rules. The leaves follow the structure of the final proof, with repeated expressions listed once. Congruences under binders can remain as a single leaf. Other assignment shapes give `null` for `simpEvidence`.
- The trace includes composite wrappers and generated tactic nodes. Mathlib's `simp_rw` can carry simplification evidence on its generated `simp` children.

| Option | Default | Effect |
|---|---|---|
| <code>"ProjectDir"</code> | <code>Automatic</code> | The Lake project used to resolve built imports. The default uses the project containing the source. |
| <code>"ModuleSetup"</code> | <code>None</code> | A [File]() containing Lean's module setup JSON, with the original build's imports and options. |
