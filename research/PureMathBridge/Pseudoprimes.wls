(* wolframscript -f Pseudoprimes.wls slice.wxf : PureMath's CarmichaelNumberQ, for n > 1, and FermatPseudoprimeQ, for n > 2 and
   a > 1, as TypeTheory reads their definitions, are Mathlib's Nat.IsCarmichael n, and Nat.FermatPsp n a with a < n, which
   Mathlib does not ask for. The slice has the theorems Pseudoprimes.roots.txt names, from Pseudoprimes.lean in PureMath's
   formal/bridge. PUREMATH_DIR names PureMath's paclet folder, at e1b59ab17. *)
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
native["NumberTheory/IntegerCounting.wl", {"leastCommonMultiple", "threeTest", "threeTestRight", "carmichaelMathlib"}];
store = Fold[readStore[#1, With[{have = #1}, Select[TypeTheoryFormalize[#2, base], ! KeyExistsQ[have, First[#]]&]]]&, store,
    Unevaluated[{CarmichaelNumberQ, FermatPseudoprimeQ}]
];

prove["carmichaelNumberMathlib", ForAll[{Typed[n, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 1]]]}, Equivalent[CarmichaelNumberQ[n], "Nat.IsCarmichael"[n[["element"]]]]],
    Function[{Typed[n, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 1]]]}, "equivalentIntroduction"[
        Function[{Typed[h, CarmichaelNumberQ[n]]}, "PureMath.carmichael_of"[n[["element"]], "lessEqualToLean"[2, n[["element"]], n[["proof"]]], "contraposition"["primeMathlib"[n[["element"]]], "andEliminationLeft"[h]], "forward"["squareFreeMathlib"[n[["element"]]], "andEliminationLeft"["andEliminationRight"[h]]], Construct["equalitySubstitution", NonNegativeIntegers, Function[{Typed[z, NonNegativeIntegers]}, Construct["Dvd.dvd", NonNegativeIntegers, "Nat.instDvd", z, Subtract[n[["element"]], 1]]], CarmichaelLambda[n[["element"]]], "TypeTheory.carmichael"[n[["element"]]], "carmichaelMathlib"[n[["element"]]], "forward"["divisibleMathlib"[Subtract[n[["element"]], 1], CarmichaelLambda[n[["element"]]]], "andEliminationRight"["andEliminationRight"[h]]]]]],
        Function[{Typed[h, "Nat.IsCarmichael"[n[["element"]]]]}, "andIntroduction"[Function[{Typed[w, PrimeQ[n[["element"]]]]}, "PureMath.carmichael_prime"[n[["element"]], h]["forward"["primeMathlib"[n[["element"]]], w]]], "andIntroduction"["backward"["squareFreeMathlib"[n[["element"]]], "PureMath.carmichael_squarefree"[n[["element"]], h]], "backward"["divisibleMathlib"[Subtract[n[["element"]], 1], CarmichaelLambda[n[["element"]]]], Construct["equalitySubstitution", NonNegativeIntegers, Function[{Typed[z, NonNegativeIntegers]}, Construct["Dvd.dvd", NonNegativeIntegers, "Nat.instDvd", z, Subtract[n[["element"]], 1]]], "TypeTheory.carmichael"[n[["element"]]], CarmichaelLambda[n[["element"]]], "equalitySymmetry"["carmichaelMathlib"[n[["element"]]]], "PureMath.carmichael_divides"[n[["element"]], h]]]]]]]]
];
prove["fermatPseudoprimeMathlib", ForAll[{Typed[n, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 2]]], Typed[a, Subtype[Function[{Typed[i, NonNegativeIntegers]}, 1 < i]]]}, Equivalent[FermatPseudoprimeQ[n, a], "PureMath.fermatPseudoprime"[n[["element"]], a[["element"]]]]],
    Function[{Typed[n, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 2]]], Typed[a, Subtype[Function[{Typed[i, NonNegativeIntegers]}, 1 < i]]]}, "equivalentIntroduction"[
        Function[{Typed[h, FermatPseudoprimeQ[n, a]]}, "PureMath.Pseudoprimes.fermat_of"[n[["element"]], a[["element"]], "lessEqualToLean"[3, n[["element"]], n[["proof"]]], "lessEqualToLean"[2, a[["element"]], a[["proof"]]], "contraposition"["primeMathlib"[n[["element"]]], "andEliminationLeft"["andEliminationLeft"[h]]], "lessEqualToLean"[a[["element"]] + 1, n[["element"]], "andEliminationLeft"["andEliminationRight"["andEliminationLeft"[h]]]], "equalityTransitivity"["equalitySymmetry"["powerModMathlib"[a[["element"]], Subtract[n[["element"]], 1], n[["element"]]]], "andEliminationRight"[h]]]],
        Function[{Typed[h, "PureMath.fermatPseudoprime"[n[["element"]], a[["element"]]]]}, "andIntroduction"["andIntroduction"[Function[{Typed[w, PrimeQ[n[["element"]]]]}, "PureMath.Pseudoprimes.fermat_prime"[n[["element"]], a[["element"]], h]["forward"["primeMathlib"[n[["element"]]], w]]], "andIntroduction"["lessEqualFromLean"[a[["element"]] + 1, n[["element"]], "PureMath.fermat_below"[n[["element"]], a[["element"]], h]], "equalityTransitivity"["gcdMathlib"[a[["element"]], n[["element"]]], "PureMath.fermat_coprime"[n[["element"]], a[["element"]], "lessEqualToLean"[2, a[["element"]], a[["proof"]]], h]]]], "equalityTransitivity"["powerModMathlib"[a[["element"]], Subtract[n[["element"]], 1], n[["element"]]], "PureMath.fermat_power"[n[["element"]], a[["element"]], "lessEqualToLean"[2, a[["element"]], a[["proof"]]], h]]]]]]
];
refuse["carmichaelNumberNext", ForAll[{Typed[n, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 1]]]}, Equivalent[CarmichaelNumberQ[n], "Nat.IsCarmichael"[n[["element"]] + 1]]], "carmichaelNumberMathlib"];
refuse["fermatPseudoprimeAnyBase", ForAll[{Typed[n, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 2]]], Typed[a, Subtype[Function[{Typed[i, NonNegativeIntegers]}, 1 < i]]]}, Equivalent[FermatPseudoprimeQ[n, a], "Nat.FermatPsp"[n[["element"]], a[["element"]]]]], "fermatPseudoprimeMathlib"];
refuse["fermatPseudoprimeSwapped", ForAll[{Typed[n, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 2]]], Typed[a, Subtype[Function[{Typed[i, NonNegativeIntegers]}, 1 < i]]]}, Equivalent[FermatPseudoprimeQ[n, a], "PureMath.fermatPseudoprime"[a[["element"]], n[["element"]]]]], "fermatPseudoprimeMathlib"];
finish[]
