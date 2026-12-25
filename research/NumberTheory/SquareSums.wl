(* SquaresR is the number of tuples of integers with a given sum of squares, but 0 for no squares. Needs Partitions.wl and
   Bernoulli.wl in store. *)
prove["squaresRMathlib", ForAll[{Typed[d, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, SquaresR[d, n] == "TypeTheory.squaresCount"[d, n]],
    Function[{Typed[d, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, "TypeTheory.squaresCount_eq"[d, n]]
];
prove["integerSquaresRMathlib", ForAll[{Typed[d, NonNegativeIntegers], Typed[x, Integers]}, SquaresR[d, x] == "TypeTheory.integerSquaresCount"[d, "integerToLean"[x]]],
    Function[{Typed[d, NonNegativeIntegers], Typed[x, Integers]}, "naturalDecision"["integerLessEqualDecidable"["integerAddition"[x, "integerOfNatural"[1]], "integerOfNatural"[0]], 0, SquaresR[d, "integerAbsoluteNatural"[x]], "TypeTheory.integerSquaresCount"[d, "integerToLean"[x]],
        Function[{Typed[h, "integerLess"[x, "integerOfNatural"[0]]]}, "TypeTheory.integerSquaresCount_negative"[d, "integerToLean"[x], "forward"["lessZeroToLean"[x], h]]],
        Function[{Typed[h, Not["integerLess"[x, "integerOfNatural"[0]]]]}, "equalityTransitivity"["equalityTransitivity"["squaresRMathlib"[d, "integerAbsoluteNatural"[x]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.squaresCount"[d, z]], "absoluteMathlib"[x]]],
            "TypeTheory.integerSquaresCount_nonnegative"[d, "integerToLean"[x], "contraposition"["lessZeroToLean"[x], h]]]]]]
];
