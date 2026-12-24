(* ::Package:: *)

PacletObject[
  <|
    "Name" -> "Wolfram/LeanLink",
    "Description" -> "Native link between Wolfram Language and Lean 4",
    "Creator" -> "Nik Murzin",
    "License" -> "MIT",
    "PublisherID" -> "Wolfram",
    "Version" -> "1.4.1",
    "WolframVersion" -> "14.0+",
    "PrimaryContext" -> "Wolfram`LeanLink`",
    "Categories" -> {"Mathematics", "Logic"},
    "Extensions" -> {
      {
        "Kernel",
        "Root" -> "Kernel",
        "Context" -> {"Wolfram`LeanLink`"},
        "Symbols" -> {
          "Wolfram`LeanLink`ImportDOT",
          "Wolfram`LeanLink`InstallLeanToolchain",
          "Wolfram`LeanLink`InstallMathlib",
          "Wolfram`LeanLink`LeanApp",
          "Wolfram`LeanLink`LeanBVar",
          "Wolfram`LeanLink`LeanBuild",
          "Wolfram`LeanLink`LeanCallGraph",
          "Wolfram`LeanLink`LeanCompile",
          "Wolfram`LeanLink`LeanConst",
          "Wolfram`LeanLink`LeanConstant",
          "Wolfram`LeanLink`LeanConstantInfo",
          "Wolfram`LeanLink`LeanEnvironment",
          "Wolfram`LeanLink`LeanEvaluate",
          "Wolfram`LeanLink`LeanExport",
          "Wolfram`LeanLink`LeanExportString",
          "Wolfram`LeanLink`LeanExpr",
          "Wolfram`LeanLink`LeanExprGraph",
          "Wolfram`LeanLink`LeanFVar",
          "Wolfram`LeanLink`LeanForall",
          "Wolfram`LeanLink`LeanFreeEnvironment",
          "Wolfram`LeanLink`LeanGoal",
          "Wolfram`LeanLink`LeanImport",
          "Wolfram`LeanLink`LeanImportString",
          "Wolfram`LeanLink`LeanLam",
          "Wolfram`LeanLink`LeanLet",
          "Wolfram`LeanLink`LeanLevelIMax",
          "Wolfram`LeanLink`LeanLevelMVar",
          "Wolfram`LeanLink`LeanLevelMax",
          "Wolfram`LeanLink`LeanLevelParam",
          "Wolfram`LeanLink`LeanLevelSucc",
          "Wolfram`LeanLink`LeanLevelZero",
          "Wolfram`LeanLink`LeanListConstants",
          "Wolfram`LeanLink`LeanListTheorems",
          "Wolfram`LeanLink`LeanLitNat",
          "Wolfram`LeanLink`LeanLitStr",
          "Wolfram`LeanLink`LeanLoadEnvironment",
          "Wolfram`LeanLink`LeanMVar",
          "Wolfram`LeanLink`LeanNoValue",
          "Wolfram`LeanLink`LeanProj",
          "Wolfram`LeanLink`LeanSort",
          "Wolfram`LeanLink`LeanState",
          "Wolfram`LeanLink`LeanTactic",
          "Wolfram`LeanLink`LeanTacticReplay",
          "Wolfram`LeanLink`LeanTacticTrace",
          "Wolfram`LeanLink`LeanTacticsToTypeTheory",
          "Wolfram`LeanLink`LeanTerm",
          "Wolfram`LeanLink`LeanToFunction",
          "Wolfram`LeanLink`LeanToTypeTheory",
          "Wolfram`LeanLink`$LeanNotation",
          "Wolfram`LeanLink`$LeanToolchain",
          "Wolfram`LeanLink`LeanTruncated",
          "Wolfram`LeanLink`LeanValue",
          "Wolfram`LeanLink`LeanVerify",
          "Wolfram`LeanLink`MathlibInstallation",
          "Wolfram`LeanLink`ProofToLean",
          "Wolfram`LeanLink`TypeTheoryToLean"
        }
      },
      {
        "Asset",
        "Root" -> "Assets",
        "Assets" -> {
          {"CodeLean", "code.lean"},
          {"Examples", "Examples.lean"},
          {"Elan", "Elan.json"},
          {"Mathlib", "Mathlib"},
          {"LeanToolchain", "lean-toolchain"}
        }
      },
      {
        "Documentation",
        "Language" -> "English",
        "MainPage" -> "Guides/LeanLink"
      },
      (* The repository builds the published paclet from its DECLARED extensions,
         so without this the per-platform shims are dropped: the paclet installs
         and loads, then dies at the first Lean call. That is how 1.0.6 and 1.0.7
         shipped. *)
      {
        "LibraryLink",
        "Root" -> "LibraryResources"
      }
    },
    "Keywords" -> {
      "Lean",
      "Lean 4",
      "theorem prover",
      "proof assistant",
      "dependent types",
      "type theory",
      "formal verification",
      "Mathlib"
    }
  |>
]
