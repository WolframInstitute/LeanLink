(* wolframscript -f Discriminants.wls slice.wxf : PureMath's FundamentalDiscriminantQ, as TypeTheory reads its definition, is
   Mathlib's Int.IsFundamentalDiscr, for every integer. Predicates.wls proves it the predicate PureMath's Lean files define, by
   cases mod 4; PureMath.fundamentalDiscriminant_iff, in Discriminants.lean there, proves that one Mathlib's. The slice has the
   theorems Discriminants.roots.txt names. PUREMATH_DIR names PureMath's paclet folder, at e1b59ab17. *)
research = ParentDirectory[DirectoryName[$InputFileName]];
Get[FileNameJoin[{research, "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
store = importStore[Last[$ScriptCommandLine]];
after["PureMathBridge/Predicates.wls", {"remainderByFour", "quotientByFour", "quotientRemainderByFour", "quotientSquareFree", "fundamentalDiscriminantMathlib"}];

prove["fundamentalDiscriminantIsMathlib",
    ForAll[{Typed[d, Integers]}, Equivalent[FundamentalDiscriminantQ[d], "Int.IsFundamentalDiscr"["integerToLean"[d]]]],
    Function[{Typed[d, Integers]}, "equivalentIntroduction"[
        Function[{Typed[g, FundamentalDiscriminantQ[d]]}, "forward"["PureMath.fundamentalDiscriminant_iff"["integerToLean"[d]], "forward"["fundamentalDiscriminantMathlib"[d], g]]],
        Function[{Typed[g, "Int.IsFundamentalDiscr"["integerToLean"[d]]]}, "backward"["fundamentalDiscriminantMathlib"[d], "backward"["PureMath.fundamentalDiscriminant_iff"["integerToLean"[d]], g]]]]]
];
refuse["fundamentalDiscriminantIsMathlibNegated",
    ForAll[{Typed[d, Integers]}, Equivalent[FundamentalDiscriminantQ[d], "Int.IsFundamentalDiscr"["Int.neg"["integerToLean"[d]]]]], "fundamentalDiscriminantIsMathlib"];
finish[]
