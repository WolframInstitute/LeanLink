(* wolframscript -f PrimitiveRootQ.wls slice.wxf : PureMath's PrimitiveRootQ, on an integer g and a positive m, as TypeTheory
   reads its definition, says that g and m have greatest common divisor 1 and that Mathlib's order of g in ZMod m is its
   totient of m. This is the predicate: the function PrimitiveRoot is in NumberTheory.wls. The slice has the theorems
   PrimitiveRootQ.roots.txt names. PUREMATH_DIR names PureMath's paclet folder, at e1b59ab17. *)
research = ParentDirectory[DirectoryName[$InputFileName]];
Get[FileNameJoin[{research, "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
store = importStore[Last[$ScriptCommandLine]];
native["IntegerConversion/IntegerConversion.wl"];
Scan[native["NumberTheory/" <> #]&, {"NaturalFunctions.wl", "IntegerFunctions.wl", "JacobiSymbol.wl"}];
native["IntegerConversion/RationalConversion.wl"];
Scan[native["NumberTheory/" <> #]&,
    {"RationalFunctions.wl", "PrimeFactors.wl", "CountingFunctions.wl", "RationalRounding.wl", "IntegerExtensions.wl", "Searches.wl"}
];
store = readStore[store, Select[TypeTheoryFormalize[PrimitiveRootQ, base], ! KeyExistsQ[store, First[#]]&]];

prove["primitiveRootQMathlib", ForAll[{Typed[g, Integers], Typed[m, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]}, Equivalent[PrimitiveRootQ[g, m], "PureMath.primitiveRoot"["integerToLean"[g], m[["element"]]]]],
    Function[{Typed[g, Integers], Typed[m, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]}, "equivalentIntroduction"[
        Function[{Typed[h, PrimitiveRootQ[g, m]]}, "PureMath.primitiveRoot_of"["integerToLean"[g], m[["element"]], "equalityTransitivity"["equalitySymmetry"["equalityTransitivity"["integerGCDMathlib"[g, "integerOfNatural"[m[["element"]]]], "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.gcd"["integerToLean"[g], z]], "integerToLeanOfNatural"[m[["element"]]]]]], "andEliminationLeft"[h]], "equalityTransitivity"["equalitySymmetry"["multiplicativeOrderMathlib"[g, m[["element"]], m[["proof"]]]], "equalityTransitivity"["andEliminationRight"[h], "eulerPhiMathlib"[m[["element"]]]]]]],
        Function[{Typed[h, "PureMath.primitiveRoot"["integerToLean"[g], m[["element"]]]]}, "andIntroduction"["equalityTransitivity"["equalityTransitivity"["integerGCDMathlib"[g, "integerOfNatural"[m[["element"]]]], "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.gcd"["integerToLean"[g], z]], "integerToLeanOfNatural"[m[["element"]]]]], "PureMath.primitiveRoot_coprime"["integerToLean"[g], m[["element"]], h]], "equalityTransitivity"["multiplicativeOrderMathlib"[g, m[["element"]], m[["proof"]]], "equalityTransitivity"["PureMath.primitiveRoot_order"["integerToLean"[g], m[["element"]], h], "equalitySymmetry"["eulerPhiMathlib"[m[["element"]]]]]]]]]]
];
refuse["primitiveRootNext", ForAll[{Typed[g, Integers], Typed[m, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]}, Equivalent[PrimitiveRootQ[g, m], "PureMath.primitiveRoot"["integerToLean"[g], m[["element"]] + 1]]], "primitiveRootQMathlib"];
refuse["primitiveRootOfNegation", ForAll[{Typed[g, Integers], Typed[m, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]}, Equivalent[PrimitiveRootQ[g, m], "PureMath.primitiveRoot"["Int.neg"["integerToLean"[g]], m[["element"]]]]], "primitiveRootQMathlib"];
finish[]
