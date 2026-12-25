(* wolframscript -f Triangles.wls slice.wxf : PureMath's NarayanaNumber[n, k] and LahNumber[n, k], as TypeTheory reads their
   definitions, are the natural numbers PureMath.narayana n k and PureMath.lah n k of Triangles.lean, for 1 <= k <= n. The
   readings keep that n and k are positive and lose k <= n, so every statement has it as a hypothesis: PureMath leaves
   NarayanaNumber[2, 3] as it is, where the reading has the value 0. The slice has the theorems Triangles.roots.txt names.
   PUREMATH_DIR names PureMath's paclet folder, at e1b59ab17. *)
research = ParentDirectory[DirectoryName[$InputFileName]];
Get[FileNameJoin[{research, "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
store = importStore[Last[$ScriptCommandLine]];
native["IntegerConversion/IntegerConversion.wl"];
native["NumberTheory/NaturalFunctions.wl"];
native["NumberTheory/IntegerFunctions.wl"];
native["IntegerConversion/RationalConversion.wl"];
native["NumberTheory/RationalProducts.wl"];
store = Fold[readStore[#1, TypeTheoryFormalize[#2, #1]]&, store, Unevaluated[{NarayanaNumber, LahNumber}]];

native["NumberTheory/Factorial.wl", {"factorialMathlib"}];
With[{image = Unevaluated["Rat.ofInt"["Int.ofNat"["Nat.choose"[n, k]]]], term = Unevaluated["rationalOfInteger"["integerOfNatural"[Binomial[n, k]]]]},
proveChain["binomialToRat", ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, "rationalToLean"[term] == image], {Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]},
    "naturalToRat"[Binomial[n, k]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Rat.ofInt"["Int.ofNat"[z]]], "binomialMathlib"[n, k]]
]
];
With[{positive = Unevaluated[Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]},
With[{
    q = Unevaluated["rationalOfInteger"["integerOfNatural"[n[["element"]]]]],
    lower = Unevaluated["rationalOfInteger"["integerOfNatural"[Binomial[n[["element"]], Subtract[k[["element"]], 1]]]]],
    leanLower = Unevaluated["Rat.ofInt"["Int.ofNat"["Nat.choose"[n[["element"]], Subtract[k[["element"]], 1]]]]],
    leanInverse = Unevaluated["Rat.inv"["Rat.ofInt"["Int.ofNat"[n[["element"]]]]]],
    number = Unevaluated["PureMath.narayana"[n[["element"]], k[["element"]]]]
},
prove["narayanaToLean",
    ForAll[{Typed[n, positive], Typed[k, positive], Typed[h, k[["element"]] <= n[["element"]]]}, "rationalToLean"[NarayanaNumber[n, k]] == "Rat.ofInt"["Int.ofNat"[number]]],
    Function[{Typed[n, positive], Typed[k, positive], Typed[h, k[["element"]] <= n[["element"]]]}, "equalityTransitivity"[
        "productToRat"["rationalOfInteger"["integerOfNatural"[Binomial[n[["element"]], k[["element"]]]]], "rationalMultiplication"[lower, "rationalInverse"[q]],
            "Rat.ofInt"["Int.ofNat"["Nat.choose"[n[["element"]], k[["element"]]]]], "Rat.mul"[leanLower, leanInverse], "binomialToRat"[n[["element"]], k[["element"]]],
            "productToRat"[lower, "rationalInverse"[q], leanLower, leanInverse, "binomialToRat"[n[["element"]], Subtract[k[["element"]], 1]],
                "equalityTransitivity"["rationalToLeanInverse"[q], "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.inv"[z]], "naturalToRat"[n[["element"]]]]]]],
        "PureMath.narayana_eq"[n[["element"]], k[["element"]], "lessEqualToLean"[1, k[["element"]], k[["proof"]]], "lessEqualToLean"[k[["element"]], n[["element"]], h]]]]
];
(* so the rational number is a natural one *)
prove["narayanaMathlib",
    ForAll[{Typed[n, positive], Typed[k, positive], Typed[h, k[["element"]] <= n[["element"]]]}, NarayanaNumber[n, k] == "rationalOfInteger"["integerOfNatural"[number]]],
    Function[{Typed[n, positive], Typed[k, positive], Typed[h, k[["element"]] <= n[["element"]]]}, "rationalToLeanInjective"[NarayanaNumber[n, k], "rationalOfInteger"["integerOfNatural"[number]],
        "equalityTransitivity"["narayanaToLean"[n, k, h], "equalitySymmetry"["naturalToRat"[number]]]]]
];
prove["narayanaExact",
    ForAll[{Typed[n, positive], Typed[k, positive], Typed[h, k[["element"]] <= n[["element"]]]}, n[["element"]] "PureMath.narayana"[n[["element"]], k[["element"]]] == Binomial[n[["element"]], k[["element"]]] Binomial[n[["element"]], Subtract[k[["element"]], 1]]],
    Function[{Typed[n, positive], Typed[k, positive], Typed[h, k[["element"]] <= n[["element"]]]}, "equalityTransitivity"[
        "PureMath.narayana_exact"[n[["element"]], k[["element"]], "lessEqualToLean"[1, k[["element"]], k[["proof"]]], "lessEqualToLean"[k[["element"]], n[["element"]], h]],
        "equalityTransitivity"[
            "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, z "Nat.choose"[n[["element"]], Subtract[k[["element"]], 1]]], "equalitySymmetry"["binomialMathlib"[n[["element"]], k[["element"]]]]],
            "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, Binomial[n[["element"]], k[["element"]]] z], "equalitySymmetry"["binomialMathlib"[n[["element"]], Subtract[k[["element"]], 1]]]]]]]
]
];
proveChain["lahMathlib",
    ForAll[{Typed[n, positive], Typed[k, positive], Typed[h, k[["element"]] <= n[["element"]]]}, LahNumber[n, k] == "PureMath.lah"[n[["element"]], k[["element"]]]],
    {Typed[n, positive], Typed[k, positive], Typed[h, k[["element"]] <= n[["element"]]]},
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, z Quotient[Factorial[n[["element"]]], Factorial[k[["element"]]]]], "binomialMathlib"[Subtract[n[["element"]], 1], Subtract[k[["element"]], 1]]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Nat.choose"[Subtract[n[["element"]], 1], Subtract[k[["element"]], 1]] z], "quotientMathlib"[Factorial[n[["element"]]], Factorial[k[["element"]]]]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Nat.choose"[Subtract[n[["element"]], 1], Subtract[k[["element"]], 1]] "Nat.div"[z, Factorial[k[["element"]]]]], "factorialMathlib"[n[["element"]]]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Nat.choose"[Subtract[n[["element"]], 1], Subtract[k[["element"]], 1]] "Nat.div"["Nat.factorial"[n[["element"]]], z]], "factorialMathlib"[k[["element"]]]],
    "PureMath.lah_eq"[n[["element"]], k[["element"]], "lessEqualToLean"[k[["element"]], n[["element"]], h]]
];
(* 36 at (4, 2); and 0 at (2, 3), which PureMath leaves unevaluated: the reading has a larger domain *)
prove["lahAtFourTwo", ForAll[{Typed[g, 4 > 0], Typed[h, 2 > 0]}, LahNumber[Construct["subtype", NonNegativeIntegers, Function[{Typed[i, NonNegativeIntegers]}, i > 0], 4, g], Construct["subtype", NonNegativeIntegers, Function[{Typed[i, NonNegativeIntegers]}, i > 0], 2, h]] == 36], Function[{Typed[g, 4 > 0], Typed[h, 2 > 0]}, "equalityReflexivity"[36]]];
prove["lahOutsideTheDomain", ForAll[{Typed[g, 2 > 0], Typed[h, 3 > 0]}, LahNumber[Construct["subtype", NonNegativeIntegers, Function[{Typed[i, NonNegativeIntegers]}, i > 0], 2, g], Construct["subtype", NonNegativeIntegers, Function[{Typed[i, NonNegativeIntegers]}, i > 0], 3, h]] == 0], Function[{Typed[g, 2 > 0], Typed[h, 3 > 0]}, "equalityReflexivity"[0]]];
refuse["lahAtFourTwoFalse", ForAll[{Typed[g, 4 > 0], Typed[h, 2 > 0]}, LahNumber[Construct["subtype", NonNegativeIntegers, Function[{Typed[i, NonNegativeIntegers]}, i > 0], 4, g], Construct["subtype", NonNegativeIntegers, Function[{Typed[i, NonNegativeIntegers]}, i > 0], 2, h]] == 72], Function[{Typed[g, 4 > 0], Typed[h, 2 > 0]}, "equalityReflexivity"[72]]];
(* the guarded proofs do not prove the statements without k <= n; that is no proof that those statements are false, and
   lahOutsideTheDomain has one value where the formula holds and PureMath's function is not defined *)
refuse["lahWithoutTheGuard", ForAll[{Typed[n, positive], Typed[k, positive]}, LahNumber[n, k] == "PureMath.lah"[n[["element"]], k[["element"]]]], "lahMathlib"];
refuse["narayanaWithoutTheGuard", ForAll[{Typed[n, positive], Typed[k, positive]}, NarayanaNumber[n, k] == "rationalOfInteger"["integerOfNatural"["PureMath.narayana"[n[["element"]], k[["element"]]]]]], "narayanaMathlib"];
refuse["narayanaIsNotLah", ForAll[{Typed[n, positive], Typed[k, positive], Typed[h, k[["element"]] <= n[["element"]]]}, NarayanaNumber[n, k] == "rationalOfInteger"["integerOfNatural"["PureMath.lah"[n[["element"]], k[["element"]]]]]], "narayanaMathlib"]
];
finish[]
