(* wolframscript -f IntegerConversion.wls slice.wxf : TypeTheory's Integers, a quotient of pairs of natural numbers, and
   Lean's Int, an inductive type, are the same ordered ring: "integerToLean" and "integerFromLean" are inverse to each
   other, and "integerToLean" preserves 0, 1, the natural numbers, negation, +, -, * and <=, the last both ways. The slice has
   the facts of IntegerConversion.lean, and is imported over "NumberTheory" as ../PureMathBridge/SharedStore.wls's. *)
Get[FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName]], "BridgeChecks.wl"}]];
store = importStore[Last[$ScriptCommandLine]];

native["IntegerConversion/IntegerConversion.wl"];
refuse["integerToLeanFalse", ForAll[{Typed[n, NonNegativeIntegers]}, "integerToLean"["integerOfNatural"[n]] == "Int.negSucc"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, "IntegerConversion.ofNat"[n]]];
refuse["integerToLeanOneFalse", "integerToLean"["integerOfNatural"[1]] == "Int.ofNat"[0], "integerToLeanOfNatural"[1]];
finish[]
