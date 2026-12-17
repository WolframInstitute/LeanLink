---
Template: Symbol
Name: $LeanToolchain
Context: Wolfram`LeanLink`
Paclet: Wolfram/LeanLink
URI: Wolfram/LeanLink/ref/$LeanToolchain
Keywords: [Lean, toolchain, version, runtime, lean-toolchain]
SeeAlso: [InstallLeanToolchain, InstallMathlib, LeanImport, LeanBuild]
RelatedGuides: [LeanLink]
---

## Usage

<code>[$LeanToolchain]()</code> gives the Lean toolchain LeanLink's runtime is built against, as a `lean-toolchain` file names it.

## Details & Options

- The value is a string such as `"leanprover/lean4:v4.36.0"`, the content of a Lake project's `lean-toolchain` file.
- Compiled Lean files are tied to the Lean that built them: [LeanImport]() loads only what this toolchain builds.
- [InstallLeanToolchain]() installs this toolchain, and [InstallMathlib]() installs the Mathlib release built with it.
- [LeanImport]() of a project whose `lean-toolchain` names another toolchain gives a [Failure]() with the tag `"LeanToolchainMismatch"`, whose `"ProjectToolchain"` and `"RuntimeToolchain"` are the two names.
- [LeanBuild]() builds a project with the toolchain the project pins, and warns when that is not [$LeanToolchain]().

## Basic Examples

The toolchain of this LeanLink:

```wl
$LeanToolchain
```

<!-- => "leanprover/lean4:v4.36.0" -->

Check a project's toolchain before importing from it:

```wl
dir = CreateDirectory[];
Export[FileNameJoin[{dir, "lean-toolchain"}], "leanprover/lean4:v4.35.0", "Text"];
StringTrim[Import[FileNameJoin[{dir, "lean-toolchain"}], "Text"]] === $LeanToolchain
```

<!-- => False -->

An import from that project fails, and the failure names both toolchains:

```wl
failure = LeanImport["Imports" -> {"Init.Prelude"}, "ProjectDir" -> dir]
```

<!-- => Failure with the tag "LeanToolchainMismatch": the project pins leanprover/lean4:v4.35.0 but LeanLink's runtime is leanprover/lean4:v4.36.0 -->

```wl
{failure["ProjectToolchain"], failure["RuntimeToolchain"]}
```

<!-- => {"leanprover/lean4:v4.35.0", "leanprover/lean4:v4.36.0"} -->
