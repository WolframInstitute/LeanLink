# Checking Lean tactic proofs in TypeTheory

Each Lean file is a small, independent module. The examples exercise Lean's elaborator, typed goal assignments, checking in TypeTheory and recompilation in Lean. They include automation, dependent elimination, changes to hypotheses, custom elaborator code and arithmetic reflection.

The five files named `Top*.lean` include examples for the fifty most frequent opening tokens after `by` in a lexical scan of the original Riemann hypothesis development. They also cover `split_ifs` and `noncomm_ring`. These examples were written for this test. Counting matching opening words gives no estimate of the number of proofs that will replay in that project.

The `Nested*.lean` modules exercise commands inside blocks, alternatives, conversions and combinations of tactics. The older `abel!` and `rwa` location forms are intentional. The original source includes those forms. A parser can see syntax for a tactic even when that tactic produces no goal assignment. For example, `guard_target` checks the current goal and leaves it open for `exact`.

## Check a single proof in a notebook

Set `project` to the directory of a built Mathlib v4.36.0 Lake project. Set `examples` to the directory containing these Lean files. This example has a guard and an actual assignment.

```wolfram
Needs["Wolfram`LeanLink`"]
source = ReadString[FileNameJoin[{examples, "NestedRemaining.lean"}]];
lean = LeanImportString[source, "ProjectDir" -> project, "LoadExtensions" -> False];
WithCleanup[
    checked = LeanTacticReplay[lean, "BridgeExercise.head_nested_guardTarget"];
    {checked["Proof"]["Goals"], Lookup[checked["Steps"], "Source"]},
    LeanFreeEnvironment[lean]
]
```

## Run one module

Use a compiled LeanLink build from this branch, Wolfram 15, TypeTheory and a Lean 4.36.0 Lake project with Mathlib built. The development tests use Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Pass the directory of the Lake project, including its `.lake/packages` directory. The two optional paclet directory variables select unpacked builds with `PacletInfo.wl`. Omit them to use installed paclets.

```sh
export LEANLINK_PROJECT=/path/to/built/project
export LEANLINK_DIR=/path/to/LeanLink
export TYPE_THEORY_DIR=/path/to/TypeTheory
export LEANLINK_FIXTURE=TopLogic
wolframscript -f bench/TacticBridge/Replay.wls
```

Run each module in a fresh kernel. The driver has a 255-second time limit and a 4 GiB Wolfram expression limit. Use a separate process or container memory limit for Lean and its mapped modules. The Linux tests use 6 GiB and 300 seconds overall. The driver may run code in the imported modules. Only use sources you trust.

A successful process prints a JSON record. Each proof starts in a TypeTheory environment that omits its own theorem. The driver checks the proof closes, the theorem records its tactics, each assignment has an exact UTF-8 source link, and the axiom list agrees with Lean and is contained in `{propext, Classical.choice, Quot.sound}`. It then exports the entire set in tactic style. Lean must accept the regenerated module and its bytes must match the input.

`"Refine"` checks the term assigned at each step with typed holes for unfinished subgoals. The count includes one extra refinement for the root telescope. Earlier TypeTheory versions use the separately checked step definitions of `"StepLemmas"`. The JSON record identifies the method used. `"CommandSpan"` gives the start and exclusive end of the theorem in UTF-8 bytes. `"AuthoredKinds"` lists kinds with an original tactic event. `"SourceKinds"` lists the kinds linked to actual assignments. These sets can differ when a tactic checks a condition, runs another tactic or backtracks. A tactic such as `omega` can close a goal with a single assignment. These tests check that assignment independently of the tactic's search algorithm.

For changed branch links, admissions, stale contexts, dependency ordering, recursive calls and mixed TypeTheory and Lean steps, see the `Tactic*.wlt` suites under `LeanLink/Tests`.
