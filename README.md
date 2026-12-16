# LeanLink

Wolfram Language paclet for native integration with [Lean 4](https://lean-lang.org/).

**Documentation:** [wolframcloud.com/obj/wolframinstitute/LeanLink](https://www.wolframcloud.com/obj/wolframinstitute/LeanLink)

## Install

From the [Wolfram Paclet Repository](https://resources.wolframcloud.com/PacletRepository/resources/Wolfram/LeanLink/):

```wolfram
PacletInstall["Wolfram/LeanLink"]
Needs["Wolfram`LeanLink`"]
```

LeanLink loads the Lean runtime from the toolchain it is built against. `InstallLeanToolchain[]` installs it with [elan](https://github.com/leanprover/elan), as `elan toolchain install leanprover/lean4:v4.36.0` does in a shell:

```wolfram
InstallLeanToolchain[]
```

`InstallMathlib[]` installs the Mathlib release built with that toolchain, as a Lake project, and `MathlibInstallation[]` gives its directory and status. It needs Git and curl, which Lake and Mathlib's cache tool run:

```wolfram
InstallMathlib[]
```

The TypeTheory bridge also needs the paclet [WolframInstitute/TypeTheory](https://www.wolframcloud.com/obj/wolframinstitute/TypeTheory), which it loads on first use.

```wolfram
PacletInstall[ResourceObject["https://www.wolframcloud.com/obj/wolframinstitute/DeployedResources/Paclet/WolframInstitute/TypeTheory"]]
```

## Features

- **Native LibraryLink bridge** — embeds the Lean runtime directly via a C shim, no subprocess overhead
- **Environment loading** — imports modules from Lake projects (Mathlib included), `.lean` files and source strings; queries constants, theorems, types
- **Mathlib**: `InstallMathlib` installs the Mathlib release built with LeanLink's toolchain as a Lake project, with Mathlib and its packages pinned by commit
- **Lean notation** — `"TypeForm"` prints a type with Lean's own pretty-printer, opening the namespaces you name
- **Symbolic expressions** — Lean expressions as `LeanApp`, `LeanConst`, `LeanForall`, etc., displayed in Lean notation
- **Interactive proofs** — `LeanState`/`LeanTactic` for step-by-step proof construction
- **Provenance and verification** — the axioms a theorem depends on, a kernel replay of its module that catches declarations which skipped the kernel, the module that declares it, and its source
- **Builds and evaluation** — `LeanBuild` builds a Lake project; `LeanEvaluate` runs `#eval` and returns the value as Wolfram data
- **Graphs** — expression trees and the dependency graph of a proof
- **LeanTacticReplay** — check Lean tactics in TypeTheory and link the steps to their source
- **ProofToLean** — translate equational Wolfram `ProofObject` steps into checked Lean theorems
- **TypeTheory bridge**: `LeanToTypeTheory` imports Lean constants into the Wolfram Language proof engine [TypeTheory](https://www.wolframcloud.com/obj/wolframinstitute/TypeTheory), whose own kernel checks them again: all of Lean's `Init.Prelude`, 147 whole modules of Mathlib, from `Mathlib.Basic.Nonempty` to complex analysis, derivatives, real powers, inner product spaces and the p-adic numbers, mutual and nested inductive types, string literals, quotients with their computation rule, and arithmetic on literals, which TypeTheory computes with integers as Lean's kernel does with GMP; `TypeTheoryToLean` writes TypeTheory proofs, mutual blocks included, as Lean source for Lean's kernel
- **LeanCompile** — lower Lean definitions to native code through `FunctionCompile`

## Quick Start

```wolfram
Needs["Wolfram`LeanLink`"]

(* The example environment bundled with the paclet *)
env = LeanImport[PacletObject["Wolfram/LeanLink"]["AssetLocation", "Examples"]];
env["id_proof"]["TypeForm"]
(* "∀ (P : Prop), P → P" *)

(* Prove it tactic by tactic *)
LeanTactic[{"intro P", "intro h", "exact h"}][LeanState[env["id_proof"]]]["Complete"]
(* True *)

(* A theorem from Mathlib, installed with InstallMathlib[]: LeanImport finds it *)
alg = LeanImport["Mathlib.Algebra.Group.Basic", "Filter" -> "mul_comm"];
alg["mul_comm"]["TypeForm"]
(* "∀ {G : Type u_1} [inst : CommMagma G] (a b : G), a * b = b * a" *)

alg["mul_comm"]["Module"]
(* "Mathlib.Algebra.Group.Defs" *)

(* Evaluate Lean code *)
LeanEvaluate["(List.range 10).map (· ^ 2)"]
(* {0, 1, 4, 9, 16, 25, 36, 49, 64, 81} *)
```

### Tactic proofs in both directions

The tactic bridge in this source tree needs its matching native shim. The released LeanLink 1.3.0 predates `LeanTacticReplay`. With TypeTheory 0.94.1, a complete script can start from a TypeTheory statement. For example, Lean can infer a witness while solving an equality.

```wolfram
Needs["Wolfram`LeanLink`"]
Needs["WolframInstitute`TypeTheory`"]
prelude = TypeTheoryEnvironment["Prelude"];
goal = TypeTheoryProof[
    ForAll[{Typed[a, NonNegativeIntegers]},
        Exists[{Typed[n, NonNegativeIntegers]}, n == a]],
    prelude];
script = "by
  intro a
  apply Exists.intro
  · rfl";
checked = LeanTacticReplay[goal, script, "Name" -> "WitnessByEquality"];
{checked["Proof"]["Goals"], checked["Axioms"]}
(* {{}, {}} *)

proved = checked["Environment"];
proved[checked["Name"]]["Tactics"] === checked["Tactics"]
(* True *)

source = TypeTheoryToLean[proved, checked["Name"], "ProofStyle" -> "Tactics"];
StringEndsQ[source, script <> "\n"]
(* True *)
```

Lean runs the tactic code. TypeTheory checks each assignment against the corresponding goal and its local hypotheses. Inspect `checked["Steps"]` for the source spans and goal identifiers. For a theorem in a module, use `LeanTacticReplay[env, "name"]` with its original source and imports available. Only elaborate trusted Lean code. The bridge rejects transitive dependencies on `sorryAx`. Review `"Axioms"` for other assumptions, including those introduced by native computations.

You can also start from the Lean theorem. Open its statement as an exercise and try a different proof. LeanLink leaves the original theorem out of the TypeTheory environment and refuses to use it through a second declaration.

```wolfram
lean = LeanImportString[source];
question = LeanToTypeTheory[lean, checked["Name"], "ProofStyle" -> "Goal"];
start = LeanState[lean, checked["Name"]];
done = LeanTactic[{"intro a", "exact ⟨a, rfl⟩"}][start];
replayed = LeanTacticReplay[done];
{replayed["Proof"]["Goals"], replayed["Axioms"], KeyExistsQ[question["Environment"], checked["Name"]]}
(* {{}, {}, False} *)
```

With a TypeTheory build that provides `"CoreGoals"`, `"Refine"`, `"Focus"` and `"Clear"`, you can also switch languages in the middle of a proof. Read the actual assignments from a live Lean state, choose the witness in Lean, then close the equality in TypeTheory.

```wolfram
If[MemberQ[question["Properties"], "CoreGoals"],
    middle = LeanTactic[{"intro a", "apply Exists.intro"}][start];
    transferred = LeanToTypeTheory[middle];
    chosen = LeanTactic["case w => exact a"][transferred];
    finished = TypeTheoryTactic["Reflexivity"][chosen];
    {middle["GoalCount"], Length[transferred["Goals"]], finished["Goals"]}]
(* {2, 2, {}} *)
LeanFreeEnvironment[lean];
```

You can start in TypeTheory too.

```wolfram
started = TypeTheoryTactic["Introduce", a][goal];
pending = LeanTactic["apply Exists.intro"][started];
chosen = LeanTactic["case w => exact a"][pending];
finished = TypeTheoryTactic["Reflexivity"][chosen];
finished["Goals"]
(* {} *)
```

The [tactic tutorial](docs/paclet/en/Tutorials/TacticProofs.md) also checks an equational `ProofObject` and reads its steps back from a full `.tte`. The [induction example](Notebooks/ZeroLeftIdentity.md) starts in TypeTheory and asks Lean to check the generated `by` block. The [test modules](bench/TacticBridge/) exercise tactic families from the Riemann hypothesis sources.

## Documentation

The [documentation site](https://www.wolframcloud.com/obj/wolframinstitute/LeanLink) describes the published paclet. The [guide](docs/paclet/en/Guides/LeanLink.md) and tutorials below follow this source tree.

1. [Getting Started with LeanLink](docs/paclet/en/Tutorials/LeanLinkIntro.md) introduces environments, terms, proof states and tactics.
2. [Computing with Mathlib](docs/paclet/en/Tutorials/ComputingWithMathlib.md) installs Mathlib and computes exact values.
3. [Exploring Mathlib with LeanLink](docs/paclet/en/Tutorials/ExploringMathlib.md) inspects theorems, binders and typeclasses.
4. [Exact Arithmetic Patterns](docs/paclet/en/Tutorials/ArithmeticPatterns.md) plots binomial coefficients, common divisors and totients.
5. [Observing Partial Computations](docs/paclet/en/Tutorials/PartialComputations.md) runs partial recursive codes with a bound on the number of steps.
6. [Values, Types and Checked Proofs](docs/paclet/en/Tutorials/ValuesAndProofs.md) relates evaluations, theorem proofs and noncomputable definitions.
7. [An Import Graph for Mathlib](docs/paclet/en/Tutorials/ImportGraph.md) groups module dependencies by namespace.
8. [Checking Mathlib with TypeTheory](docs/paclet/en/Tutorials/CheckingMathlib.md) checks a whole module in TypeTheory.
9. [Checking Tactic Proofs in Lean and TypeTheory](docs/paclet/en/Tutorials/TacticProofs.md) follows witnesses and branches through both proof systems and reopens an equational proof from a full `.tte` archive.

The standalone [TuringMachineSuccessor](https://www.wolframcloud.com/obj/nikm/LeanLink/TuringMachineSuccessor.nb) notebook proves that Turing machines compute successor and shows proof term graphs for every class in (2,2) and (3,2).

## Building

### Prerequisites

- [Lean 4](https://leanprover.github.io/lean4/doc/setup.html) via elan
- [Wolfram Language](https://www.wolfram.com/language/) 15.0+
- CMake 3.20+, C compiler

### Native library

```bash
./build.sh
```

This runs `lake build` for the Lean library, then compiles the C shim with CMake into `LeanLink/LibraryResources/<platform>/`: for the machine's own platform with its compiler (clang on macOS, `cc` or `$CC` on Linux), and for each other platform whose cross compiler is on `PATH` (`x86_64-linux-gnu-gcc`, `aarch64-linux-gnu-gcc`, `x86_64-w64-mingw32-gcc`). The macOS shims build only on macOS. The script fails if the machine's own shim does not build; a release needs all five (macOS ARM64 and x86-64, Linux x86-64 and ARM64, Windows x86-64), which `submit.wls` checks.

To check the Windows shim without Windows, `Native/shim/wine/test_windows_shim.sh` loads it under Wine in a Docker container, with Lean's Windows runtime next to it, and fails if any symbol it imports is missing from the DLL it names (on Windows, error 127) or if it cannot load `Init` and answer a query.

### Tests

```bash
./run_tests.wls
```

### Toolchain

`LeanLink/Assets/lean-toolchain` names the toolchain LeanLink is built against, the one `Native/lean-toolchain` pins. After changing both, `wolframscript -f update_mathlib.wls` pins the Lake project `InstallMathlib` installs, `LeanLink/Assets/Mathlib`, to the matching Mathlib release.

### Documentation

```bash
wolframscript -f build_docs.wls
```

Builds the markdown pages in `docs/paclet/en/` into notebooks under `LeanLink/Documentation/English/`, and `docs/paclet/en/ResourceDefinition.md` into `LeanLink/ResourceDefinition.nb`, with [PacletPage](https://www.wolframcloud.com/obj/wolframinstitute/DeployedResources/Paclet/WolframInstitute/PacletPage) 0.3.113, installed or in a checkout named by `PACLETPAGE_DIR`. The build stops on a page that does not convert, or whose section reads a variable that only an earlier section set. The build reuses unchanged pages from the cache. Pass `--no-cache` after rebuilding only the native library. [docs/paclet/en/DOC_GUIDE.md](docs/paclet/en/DOC_GUIDE.md) is the guide to writing the pages.

### Publishing

```bash
wolframscript -f release.wls              # the documentation site and the paclet resource
wolframscript -f release.wls --dry-run    # build and check, deploy nothing
wolframscript -f release.wls --republish  # replace this version's release, as after a docs-only fix
wolframscript -f submit.wls               # the Wolfram Paclet Repository
```

`release.wls` builds and checks the documentation as `build_docs.wls` does, then builds the paclet archive (without the Lean runtime), checks that the archive loads on its own in a fresh kernel, deploys the paclet resource, and publishes and checks the [documentation site](https://www.wolframcloud.com/obj/wolframinstitute/LeanLink). It publishes from a kernel connected as `wolframinstitute@wolframinstitute.org`. A dry run deploys nothing, runs under any login, and leaves the archive in `LeanLink/build/`, ready for `PacletInstall`. PacletPage refuses to replace a version already published from another commit: bump the version, or pass `--republish` for a documentation-only fix.

`submit.wls` submits `LeanLink/ResourceDefinition.nb` to the Paclet Repository as an account authorized for the paclet's `Wolfram` publisher ID. Each script connects as the account in `WOLFRAM_ID` / `WOLFRAM_PASSWORD` when they are set, and otherwise uses the cached login.

## Architecture

```
LeanLink/
├── LeanLink/                  # Paclet root
│   ├── PacletInfo.wl
│   ├── Kernel/                # Wolfram Language package
│   │   ├── LeanLink.wl        # Entry point
│   │   ├── Lean.wl            # Main API, pretty-printer, proof engine
│   │   ├── ProofToLean.wl     # ProofObject -> Lean transpiler
│   │   ├── TypeTheoryBridge.wl       # LeanToTypeTheory, TypeTheoryToLean: entry points
│   │   ├── TypeTheoryTranslation.wl  # The bridge, loaded with TypeTheory on first use
│   │   ├── TypeTheoryTactics.wl      # Replay Lean source and render recorded proofs
│   │   ├── Toolchain.wl       # InstallLeanToolchain; downloads and processes installations share
│   │   ├── Mathlib.wl         # InstallMathlib, MathlibInstallation
│   │   └── Utilities.wl       # ImportDOT and other helpers
│   ├── Assets/                # Bundled .lean files, hero image, the Mathlib project, elan pins
│   ├── Tests/                 # .wlt test suite
│   ├── Documentation/         # Built documentation notebooks (gitignored)
│   └── LibraryResources/      # Built shims (per-platform, gitignored)
├── Native/                    # Lean + C source
│   ├── lib/LeanLink/          # Lean 4 source
│   │   ├── EnvStore.lean      # Environment loading, WXF goal export
│   │   └── WXF.lean           # WXF binary serialization
│   └── shim/
│       ├── leanlink_shim.c    # LibraryLink C bridge
│       └── CMakeLists.txt     # Multi-platform build
├── docs/paclet/en/            # Paclet documentation sources (markdown) and DOC_GUIDE.md
├── Notebooks/                 # Standalone example notebooks (markdown sources)
├── GUIDE.md                   # Wolfram Language style guide for the sources
├── build.sh                   # Native build
├── build_docs.wls             # Documentation build (PacletPage)
├── release.wls                # Documentation site and paclet resource (PacletPage)
├── pacletpage.wl              # Settings shared by build_docs.wls and release.wls
├── submit.wls                 # Paclet Repository submission
├── typetheory_coverage.wls    # How much of a Lean library TypeTheory checks
├── update_mathlib.wls         # Pins the Mathlib project to the toolchain's release
└── run_tests.wls              # Test runner
```

## License

MIT
