(* wolframscript -f RamanujanTau.wls slice.wxf : TypeTheory's RamanujanTau is the q-expansion of Mathlib's discriminant form,
   whose coefficients are proved integers (Tau.lean). The slice has the theorems RamanujanTau.roots.txt names; it is apart
   from NumberTheory.wls because it needs Mathlib's modular forms. *)
research = ParentDirectory[DirectoryName[$InputFileName]];
Get[FileNameJoin[{research, "BridgeChecks.wl"}]];
store = importStore[Last[$ScriptCommandLine]];
native["NumberTheory/RamanujanTau.wl"];

refuse["ramanujanTauOneMore", ForAll[{Typed[n, NonNegativeIntegers]}, "integerToLean"[RamanujanTau[n]] == "TypeTheory.discriminantCoefficient"[n + 1]], "ramanujanTauMathlib"];
refuse["integerRamanujanTauOfAbsolute", ForAll[{Typed[x, Integers]}, "integerToLean"[RamanujanTau[x]] == "TypeTheory.discriminantCoefficient"["Int.natAbs"["integerToLean"[x]]]], "integerRamanujanTauMathlib"];
finish[]
