(* wolframscript -f RationalConversion.wls slice.wxf : TypeTheory's Rationals, a quotient of pairs (x, d) for x / (d + 1), and
   Lean's Rat, reduced fractions, are the same ordered field: "rationalToLean" and "rationalFromLean" are inverse to
   each other, and "rationalToLean" preserves the integers, negation, +, *, the inverse (0 for 0) and <=, the last both
   ways. The slice has the facts of IntegerConversion.lean and RationalConversion.lean. *)
Get[FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName]], "BridgeChecks.wl"}]];
store = importStore[Last[$ScriptCommandLine]];

native["IntegerConversion/IntegerConversion.wl"];
native["IntegerConversion/RationalConversion.wl"];
refuse["rationalToLeanFalse", ForAll[{Typed[x, Rationals], Typed[y, Rationals]}, "rationalToLean"["rationalAddition"[x, y]] == "Rat.mul"["rationalToLean"[x], "rationalToLean"[y]]],
    Function[{Typed[x, Rationals], Typed[y, Rationals]}, "rationalToLeanAddition"[x, y]]];
refuse["rationalToLeanInverseFalse", ForAll[{Typed[x, Rationals]}, "rationalToLean"["rationalInverse"[x]] == "rationalToLean"[x]], Function[{Typed[x, Rationals]}, "rationalToLeanInverse"[x]]];
finish[]
