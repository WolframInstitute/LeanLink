(* wolframscript -f DedekindSum.wls slice.wxf : PureMath's DedekindSum[d, c] is the Dedekind sum of Tau Ceti, the Lean library
   over Mathlib (github.com/TauCetiProject/TauCeti, v4.36.0, commit d91980bdc2, whose Mathlib is this bridge's own revision),
   for every integer d and every c > 0. Mathlib has no Dedekind sum there. PureMathBridge/DedekindSum.wls proves DedekindSum the
   sum of products of sawtooths that PureMath's Lean files define; PureMath.dedekindSum_eq_tauCeti, in DedekindSumTauCeti.lean
   there, proves that sum Tau Ceti's, whose terms have r/c in place of its sawtooth.
   What Tau Ceti proves of its sum is then proved of DedekindSum, in TypeTheory's own numbers: the reciprocity law, and that the
   sum is odd in d and has the period c. The slice has the theorems DedekindSum.roots.txt names. PUREMATH_DIR names PureMath's
   paclet folder, at e1b59ab17. *)
research = ParentDirectory[DirectoryName[$InputFileName]];
Get[FileNameJoin[{research, "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
store = importStore[Last[$ScriptCommandLine]];
after["PureMathBridge/DedekindSum.wls"];

With[{positive = Unevaluated[Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]},
proveChain["dedekindSumTauCeti",
    ForAll[{Typed[d, Integers], Typed[c, positive]}, "rationalToLean"[DedekindSum[d, c]] == "TauCeti.dedekindSum"["integerToLean"[d], "Int.ofNat"[c[["element"]]]]],
    {Typed[d, Integers], Typed[c, positive]},
    "dedekindSumMathlib"[d, c],
    "PureMath.dedekindSum_eq_tauCeti"["integerToLean"[d], c[["element"]]]
];

(* DedekindSum at a natural number, as Lean's facts have it *)
proveChain["dedekindSumOfNatural",
    ForAll[{Typed[n, NonNegativeIntegers], Typed[c, positive]}, "rationalToLean"[DedekindSum["integerOfNatural"[n], c]] == "PureMath.dedekindSum"["Int.ofNat"[n], c[["element"]]]],
    {Typed[n, NonNegativeIntegers], Typed[c, positive]},
    "dedekindSumMathlib"["integerOfNatural"[n], c],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "PureMath.dedekindSum"[z, c[["element"]]]], "integerToLeanOfNatural"[n]]
];
proveChain["dedekindSumsAdded",
    ForAll[{Typed[h, positive], Typed[c, positive]},
        "rationalToLean"["rationalAddition"[DedekindSum["integerOfNatural"[h[["element"]]], c], DedekindSum["integerOfNatural"[c[["element"]]], h]]] ==
            "Rat.add"["PureMath.dedekindSum"["Int.ofNat"[h[["element"]]], c[["element"]]], "PureMath.dedekindSum"["Int.ofNat"[c[["element"]]], h[["element"]]]]],
    {Typed[h, positive], Typed[c, positive]},
    "rationalToLeanAddition"[DedekindSum["integerOfNatural"[h[["element"]]], c], DedekindSum["integerOfNatural"[c[["element"]]], h]],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.add"[z, "rationalToLean"[DedekindSum["integerOfNatural"[c[["element"]]], h]]]], "dedekindSumOfNatural"[h[["element"]], c]],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.add"["PureMath.dedekindSum"["Int.ofNat"[h[["element"]]], c[["element"]]], z]], "dedekindSumOfNatural"[c[["element"]], h]]
];
proveChain["differenceToRat",
    ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]},
        "rationalToLean"["rationalOfInteger"["integerSubtraction"["integerOfNatural"[a], "integerOfNatural"[b]]]] == "Rat.ofInt"["Int.sub"["Int.ofNat"[a], "Int.ofNat"[b]]]],
    {Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]},
    "rationalToLeanOfInteger"["integerSubtraction"["integerOfNatural"[a], "integerOfNatural"[b]]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Rat.ofInt"[z]], "integerToLeanSubtraction"["integerOfNatural"[a], "integerOfNatural"[b]]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Rat.ofInt"["Int.sub"[z, "integerToLean"["integerOfNatural"[b]]]]], "integerToLeanOfNatural"[a]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Rat.ofInt"["Int.sub"["Int.ofNat"[a], z]]], "integerToLeanOfNatural"[b]]
]
];

(* 12 h c (s(h, c) + s(c, h)) = h^2 + c^2 + 1 - 3 h c for coprime h and c, with nothing of Lean's in the statement *)
With[{
    positive = Unevaluated[Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]],
    a = Unevaluated[h[["element"]]],
    b = Unevaluated[c[["element"]]],
    (* without the type TypeTheory reads GCD of these as an expression, and the equality as one of expressions *)
    coprime = Unevaluated[Typed[GCD[h[["element"]], c[["element"]]], NonNegativeIntegers] == 1],
    sums = Unevaluated["rationalAddition"[DedekindSum["integerOfNatural"[h[["element"]]], c], DedekindSum["integerOfNatural"[c[["element"]]], h]]]
},
prove["dedekindReciprocity",
    ForAll[{Typed[h, positive], Typed[c, positive]}, Implies[coprime,
        "rationalMultiplication"["rationalOfInteger"["integerOfNatural"[12 (a b)]], sums] == "rationalOfInteger"["integerSubtraction"["integerOfNatural"[a a + b b + 1], "integerOfNatural"[3 (a b)]]]]],
    Function[{Typed[h, positive], Typed[c, positive], Typed[g, coprime]}, "rationalToLeanInjective"[
        "rationalMultiplication"["rationalOfInteger"["integerOfNatural"[12 (a b)]], sums],
        "rationalOfInteger"["integerSubtraction"["integerOfNatural"[a a + b b + 1], "integerOfNatural"[3 (a b)]]],
        "equalityTransitivity"[
            "productToRat"["rationalOfInteger"["integerOfNatural"[12 (a b)]], sums, "Rat.ofInt"["Int.ofNat"[12 (a b)]], "Rat.add"["PureMath.dedekindSum"["Int.ofNat"[a], b], "PureMath.dedekindSum"["Int.ofNat"[b], a]],
                "naturalToRat"[12 (a b)], "dedekindSumsAdded"[h, c]],
            "equalityTransitivity"[
                "PureMath.dedekindSum_reciprocity"[a, b, "lessEqualToLean"[1, a, h[["proof"]]], "lessEqualToLean"[1, b, c[["proof"]]], "equalityTransitivity"["equalitySymmetry"["gcdMathlib"[a, b]], g]],
                "equalitySymmetry"["differenceToRat"[a a + b b + 1, 3 (a b)]]]]]]
];
(* the same proof is no proof without the condition, and none of another constant *)
refuse["dedekindReciprocityWithoutCondition",
    ForAll[{Typed[h, positive], Typed[c, positive]},
        "rationalMultiplication"["rationalOfInteger"["integerOfNatural"[12 (a b)]], sums] == "rationalOfInteger"["integerSubtraction"["integerOfNatural"[a a + b b + 1], "integerOfNatural"[3 (a b)]]]],
    "dedekindReciprocity"];
refuse["dedekindReciprocityOtherConstant",
    ForAll[{Typed[h, positive], Typed[c, positive]}, Implies[coprime,
        "rationalMultiplication"["rationalOfInteger"["integerOfNatural"[12 (a b)]], sums] == "rationalOfInteger"["integerSubtraction"["integerOfNatural"[a a + b b + 2], "integerOfNatural"[3 (a b)]]]]],
    "dedekindReciprocity"]
];

With[{
    positive = Unevaluated[Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]],
    e = Unevaluated["integerAddition"[d, "integerMultiplication"[k, "integerOfNatural"[c[["element"]]]]]]
},
prove["dedekindSumOdd",
    ForAll[{Typed[d, Integers], Typed[c, positive]}, DedekindSum["integerNegation"[d], c] == "rationalNegation"[DedekindSum[d, c]]],
    Function[{Typed[d, Integers], Typed[c, positive]}, "rationalToLeanInjective"[DedekindSum["integerNegation"[d], c], "rationalNegation"[DedekindSum[d, c]],
        "equalityTransitivity"["dedekindSumMathlib"["integerNegation"[d], c],
            "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "PureMath.dedekindSum"[z, c[["element"]]]], "integerToLeanNegation"[d]],
                "equalityTransitivity"["PureMath.dedekindSum_neg"["integerToLean"[d], c[["element"]]],
                    "equalitySymmetry"["equalityTransitivity"["rationalToLeanNegation"[DedekindSum[d, c]],
                        "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.neg"[z]], "dedekindSumMathlib"[d, c]]]]]]]]]
];
proveChain["shiftToLean",
    ForAll[{Typed[d, Integers], Typed[k, Integers], Typed[n, NonNegativeIntegers]},
        "integerToLean"["integerAddition"[d, "integerMultiplication"[k, "integerOfNatural"[n]]]] == "Int.add"["integerToLean"[d], "Int.mul"["integerToLean"[k], "Int.ofNat"[n]]]],
    {Typed[d, Integers], Typed[k, Integers], Typed[n, NonNegativeIntegers]},
    "integerToLeanAddition"[d, "integerMultiplication"[k, "integerOfNatural"[n]]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"["integerToLean"[d], z]], "integerToLeanMultiplication"[k, "integerOfNatural"[n]]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"["integerToLean"[d], "Int.mul"["integerToLean"[k], z]]], "integerToLeanOfNatural"[n]]
];
prove["dedekindSumPeriodic",
    ForAll[{Typed[d, Integers], Typed[k, Integers], Typed[c, positive]}, DedekindSum[e, c] == DedekindSum[d, c]],
    Function[{Typed[d, Integers], Typed[k, Integers], Typed[c, positive]}, "rationalToLeanInjective"[DedekindSum[e, c], DedekindSum[d, c],
        "equalityTransitivity"["dedekindSumMathlib"[e, c],
            "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "PureMath.dedekindSum"[z, c[["element"]]]], "shiftToLean"[d, k, c[["element"]]]],
                "equalityTransitivity"["PureMath.dedekindSum_add_mul_self"["integerToLean"[d], "integerToLean"[k], c[["element"]]], "equalitySymmetry"["dedekindSumMathlib"[d, c]]]]]]]
]
];
finish[]
