(* AliquotSum, AbundantQ and DeficientQ, read into store, for Aliquot.wls and Predicates.wls. Needs NaturalFunctions.wl in store *)
store = Fold[readStore[#1, TypeTheoryFormalize[#2, #1]]&, store, Unevaluated[{AliquotSum, AbundantQ, DeficientQ}]];
With[{positive = Unevaluated[Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]], s = "PureMath.properDivisorSum"},
prove["aliquotToLean", ForAll[{Typed[n, NonNegativeIntegers]}, Subtract[DivisorSigma[1, n], n] == s[n]],
    Function[{Typed[n, NonNegativeIntegers]}, "equalityTransitivity"[
        "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, Subtract[z, n]], "divisorSigmaMathlib"[1, n]], "PureMath.properDivisorSum_eq"[n]]]
];
prove["aliquotSumMathlib", ForAll[{Typed[n, positive]}, AliquotSum[n] == s[n[["element"]]]],
    Function[{Typed[n, positive]}, "aliquotToLean"[n[["element"]]]]
];
prove["lessThanToLean", ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Equivalent[a < b, "Nat.lt"[a, b]]],
    Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "equivalentIntroduction"["lessEqualToLean"[a + 1, b], "lessEqualFromLean"[a + 1, b]]]
];
prove["abundantMathlib", ForAll[{Typed[n, positive]}, Equivalent[AbundantQ[n], "Nat.Abundant"[n[["element"]]]]],
    Function[{Typed[n, positive]}, "equivalentTransitivity"[
        Construct["equalitySubstitution", NonNegativeIntegers, Function[{Typed[z, NonNegativeIntegers]}, Equivalent[AbundantQ[n], "Nat.lt"[n[["element"]], z]]],
            AliquotSum[n], s[n[["element"]]], "aliquotSumMathlib"[n], "lessThanToLean"[n[["element"]], AliquotSum[n]]],
        "equivalentIntroduction"["PureMath.abundant_of"[n[["element"]]], "PureMath.abundant_to"[n[["element"]]]]]]
];
prove["deficientMathlib", ForAll[{Typed[n, positive]}, Equivalent[DeficientQ[n], "Nat.Deficient"[n[["element"]]]]],
    Function[{Typed[n, positive]}, "equivalentTransitivity"[
        Construct["equalitySubstitution", NonNegativeIntegers, Function[{Typed[z, NonNegativeIntegers]}, Equivalent[DeficientQ[n], "Nat.lt"[z, n[["element"]]]]],
            AliquotSum[n], s[n[["element"]]], "aliquotSumMathlib"[n], "lessThanToLean"[AliquotSum[n], n[["element"]]]],
        "equivalentIntroduction"["PureMath.deficient_of"[n[["element"]]], "PureMath.deficient_to"[n[["element"]]]]]]
]
]
