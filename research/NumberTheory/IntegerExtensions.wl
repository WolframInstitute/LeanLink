(* TypeTheory's functions of an integer that it defines by the sign and the absolute value. Needs RationalRounding.wl in
   store. Mathlib has Int.fib; the values below 0 of the others are definitions in IntegerExtensions.lean. *)
(* natural numbers of known image, with either sign *)
proveChain["positiveValueToLean", ForAll[{Typed[a, NonNegativeIntegers], Typed[v, NonNegativeIntegers], Typed[h, a == v]}, "integerToLean"["integerOfNatural"[a]] == "Int.ofNat"[v]],
    {Typed[a, NonNegativeIntegers], Typed[v, NonNegativeIntegers], Typed[h, a == v]},
    "integerToLeanOfNatural"[a], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Int.ofNat"[z]], h]
];
proveChain["negativeValueToLean", ForAll[{Typed[a, NonNegativeIntegers], Typed[v, NonNegativeIntegers], Typed[h, a == v]}, "integerToLean"["integerNegation"["integerOfNatural"[a]]] == "Int.neg"["Int.ofNat"[v]]],
    {Typed[a, NonNegativeIntegers], Typed[v, NonNegativeIntegers], Typed[h, a == v]},
    "negativeToLean"[a], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Int.neg"["Int.ofNat"[z]]], h]
];
With[{negative = Unevaluated["integerLess"[x, "integerOfNatural"[0]]], decide = Unevaluated["integerLessEqualDecidable"["integerAddition"[x, "integerOfNatural"[1]], "integerOfNatural"[0]]], n = Unevaluated["integerAbsoluteNatural"[x]]},
prove["integerFibonacciMathlib", ForAll[{Typed[x, Integers]}, "integerToLean"[Fibonacci[x]] == "Int.fib"["integerToLean"[x]]],
    Function[{Typed[x, Integers]}, "decisionToLean"[decide,
        If[Mod["integerAbsoluteNatural"[x], 2] == 0, "integerNegation"["integerOfNatural"[Fibonacci["integerAbsoluteNatural"[x]]]], "integerOfNatural"[Fibonacci["integerAbsoluteNatural"[x]]]],
        "integerOfNatural"[Fibonacci["integerAbsoluteNatural"[x]]], "Int.fib"["integerToLean"[x]],
        Function[{Typed[h, negative]}, "decisionToLean"["naturalNumberEqualityDecidable"[Mod["integerAbsoluteNatural"[x], 2], 0],
            "integerNegation"["integerOfNatural"[Fibonacci["integerAbsoluteNatural"[x]]]], "integerOfNatural"[Fibonacci["integerAbsoluteNatural"[x]]], "Int.fib"["integerToLean"[x]],
            Function[{Typed[e, Mod["integerAbsoluteNatural"[x], 2] == 0]}, "equalityTransitivity"["negativeValueToLean"[Fibonacci["integerAbsoluteNatural"[x]], "Nat.fib"["integerAbsoluteNatural"[x]], "fibonacciMathlib"[n]],
                "TypeTheory.fib_even"["integerToLean"[x], n, "absoluteMathlib"[x], "forward"["lessZeroToLean"[x], h], e]]],
            Function[{Typed[e, Not[Mod["integerAbsoluteNatural"[x], 2] == 0]]}, "equalityTransitivity"["positiveValueToLean"[Fibonacci["integerAbsoluteNatural"[x]], "Nat.fib"["integerAbsoluteNatural"[x]], "fibonacciMathlib"[n]],
                "TypeTheory.fib_odd"["integerToLean"[x], n, "absoluteMathlib"[x], "forward"["lessZeroToLean"[x], h], e]]]]],
        Function[{Typed[h, Not[negative]]}, "equalityTransitivity"["positiveValueToLean"[Fibonacci["integerAbsoluteNatural"[x]], "Nat.fib"["integerAbsoluteNatural"[x]], "fibonacciMathlib"[n]],
            "TypeTheory.fib_nonnegative"["integerToLean"[x], n, "absoluteMathlib"[x], "contraposition"["lessZeroToLean"[x], h]]]]]]
];
prove["integerLucasMathlib", ForAll[{Typed[x, Integers]}, "integerToLean"[LucasL[x]] == "TypeTheory.integerLucas"["integerToLean"[x]]],
    Function[{Typed[x, Integers]}, "decisionToLean"[decide,
        If[Mod["integerAbsoluteNatural"[x], 2] == 1, "integerNegation"["integerOfNatural"[LucasL["integerAbsoluteNatural"[x]]]], "integerOfNatural"[LucasL["integerAbsoluteNatural"[x]]]],
        "integerOfNatural"[LucasL["integerAbsoluteNatural"[x]]], "TypeTheory.integerLucas"["integerToLean"[x]],
        Function[{Typed[h, negative]}, "decisionToLean"["naturalNumberEqualityDecidable"[Mod["integerAbsoluteNatural"[x], 2], 1],
            "integerNegation"["integerOfNatural"[LucasL["integerAbsoluteNatural"[x]]]], "integerOfNatural"[LucasL["integerAbsoluteNatural"[x]]], "TypeTheory.integerLucas"["integerToLean"[x]],
            Function[{Typed[e, Mod["integerAbsoluteNatural"[x], 2] == 1]}, "equalityTransitivity"["negativeValueToLean"[LucasL["integerAbsoluteNatural"[x]], "TypeTheory.lucas"["integerAbsoluteNatural"[x]], "lucasMathlib"[n]],
                "TypeTheory.lucas_odd"["integerToLean"[x], n, "absoluteMathlib"[x], "forward"["lessZeroToLean"[x], h], e]]],
            Function[{Typed[e, Not[Mod["integerAbsoluteNatural"[x], 2] == 1]]}, "equalityTransitivity"["positiveValueToLean"[LucasL["integerAbsoluteNatural"[x]], "TypeTheory.lucas"["integerAbsoluteNatural"[x]], "lucasMathlib"[n]],
                "TypeTheory.lucas_even"["integerToLean"[x], n, "absoluteMathlib"[x], "forward"["lessZeroToLean"[x], h], e]]]]],
        Function[{Typed[h, Not[negative]]}, "equalityTransitivity"["positiveValueToLean"[LucasL["integerAbsoluteNatural"[x]], "TypeTheory.lucas"["integerAbsoluteNatural"[x]], "lucasMathlib"[n]],
            "TypeTheory.lucas_nonnegative"["integerToLean"[x], n, "absoluteMathlib"[x], "contraposition"["lessZeroToLean"[x], h]]]]]]
];
prove["integerBitLengthMathlib", ForAll[{Typed[x, Integers]}, BitLength[x] == "TypeTheory.integerBits"["integerToLean"[x]]],
    Function[{Typed[x, Integers]}, "naturalDecision"[decide, BitLength[Subtract["integerAbsoluteNatural"[x], 1]], BitLength["integerAbsoluteNatural"[x]], "TypeTheory.integerBits"["integerToLean"[x]],
        Function[{Typed[h, negative]}, "equalityTransitivity"["bitLengthMathlib"[Subtract["integerAbsoluteNatural"[x], 1]],
            "TypeTheory.bits_negative"["integerToLean"[x], n, "absoluteMathlib"[x], "forward"["lessZeroToLean"[x], h]]]],
        Function[{Typed[h, Not[negative]]}, "equalityTransitivity"["bitLengthMathlib"["integerAbsoluteNatural"[x]],
            "TypeTheory.bits_nonnegative"["integerToLean"[x], n, "absoluteMathlib"[x], "contraposition"["lessZeroToLean"[x], h]]]]]]
];
(* the natural number that is x, and 0 below 0 *)
prove["naturalPartToLean", ForAll[{Typed[x, Integers]}, If[negative, 0, "integerAbsoluteNatural"[x]] == "Int.toNat"["integerToLean"[x]]],
    Function[{Typed[x, Integers]}, "naturalDecision"[decide, 0, "integerAbsoluteNatural"[x], "Int.toNat"["integerToLean"[x]],
        Function[{Typed[h, negative]}, "TypeTheory.toNat_negative"["integerToLean"[x], "forward"["lessZeroToLean"[x], h]]],
        Function[{Typed[h, Not[negative]]}, "equalityTransitivity"["absoluteMathlib"[x], "TypeTheory.toNat_nonnegative"["integerToLean"[x], "contraposition"["lessZeroToLean"[x], h]]]]]]
];
prove["integerPerfectMathlib", ForAll[{Typed[x, Integers]}, Equivalent[PerfectNumberQ[x], "Nat.Perfect"["Int.toNat"["integerToLean"[x]]]]],
    Function[{Typed[x, Integers]}, Construct["equalitySubstitution", NonNegativeIntegers, Function[{Typed[z, NonNegativeIntegers]}, Equivalent[PerfectNumberQ[x], "Nat.Perfect"[z]]],
        If[negative, 0, "integerAbsoluteNatural"[x]], "Int.toNat"["integerToLean"[x]], "naturalPartToLean"[x], "perfectMathlib"[If[negative, 0, "integerAbsoluteNatural"[x]]]]]
];
prove["integerMersenneMathlib", ForAll[{Typed[x, Integers]}, Equivalent[MersennePrimeExponentQ[x], "Nat.Prime"[Subtract[2^"Int.toNat"["integerToLean"[x]], 1]]]],
    Function[{Typed[x, Integers]}, Construct["equalitySubstitution", NonNegativeIntegers, Function[{Typed[z, NonNegativeIntegers]}, Equivalent[MersennePrimeExponentQ[x], "Nat.Prime"[Subtract[2^z, 1]]]],
        If[negative, 0, "integerAbsoluteNatural"[x]], "Int.toNat"["integerToLean"[x]], "naturalPartToLean"[x], "mersenneMathlib"[If[negative, 0, "integerAbsoluteNatural"[x]]]]]
]
];
proveChain["integerDivisorSigmaMathlib", ForAll[{Typed[k, NonNegativeIntegers], Typed[x, Integers]}, DivisorSigma[k, x] == "TypeTheory.sigma"[k, "Int.natAbs"["integerToLean"[x]]]],
    {Typed[k, NonNegativeIntegers], Typed[x, Integers]},
    "divisorSigmaMathlib"[k, "integerAbsoluteNatural"[x]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.sigma"[k, z]], "absoluteMathlib"[x]]
];
proveChain["integerLengthOfIntegerMathlib", ForAll[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, IntegerLength[x, b] == "TypeTheory.digitsLength"["Int.natAbs"["integerToLean"[x]], b]],
    {Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]},
    "integerLengthMathlib"["integerAbsoluteNatural"[x], b, h], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.digitsLength"[z, b]], "absoluteMathlib"[x]]
];
proveChain["integerExponentOfIntegerMathlib",
    ForAll[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[h, 1 <= "integerAbsoluteNatural"[x]], Typed[g, 2 <= b]}, IntegerExponent[x, b] == "TypeTheory.exponent"[b, "Int.natAbs"["integerToLean"[x]]]],
    {Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[h, 1 <= "integerAbsoluteNatural"[x]], Typed[g, 2 <= b]},
    "integerExponentMathlib"["integerAbsoluteNatural"[x], b, h, g], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.exponent"[b, z]], "absoluteMathlib"[x]]
];

(* === polygonal numbers === *)
proveChain["halfOfToLean", ForAll[{Typed[y, Integers], Typed[u, "Int"], Typed[h, "integerToLean"[y] == u]}, "integerToLean"["integerQuotient"[y, "integerOfNatural"[2]]] == "Int.fdiv"[u, "Int.ofNat"[2]]],
    {Typed[y, Integers], Typed[u, "Int"], Typed[h, "integerToLean"[y] == u]},
    "integerQuotientMathlib"[y, "integerOfNatural"[2]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.fdiv"["integerToLean"[y], z]], "integerToLeanOfNatural"[2]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.fdiv"[z, "Int.ofNat"[2]]], h]
];
proveChain["triangularMathlib", ForAll[{Typed[n, Integers]}, "integerToLean"[PolygonalNumber[n]] == "TypeTheory.triangular"["integerToLean"[n]]], {Typed[n, Integers]},
    "halfOfToLean"["integerMultiplication"[n, "integerAddition"[n, "integerOfNatural"[1]]], "Int.mul"["integerToLean"[n], "Int.add"["integerToLean"[n], "Int.ofNat"[1]]],
        "equalityTransitivity"["integerToLeanMultiplication"[n, "integerAddition"[n, "integerOfNatural"[1]]],
            "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"["integerToLean"[n], z]], "integerToLeanShift"[n, 1]]]],
    "TypeTheory.triangular_eq"["integerToLean"[n]]
];
proveChain["minusNaturalToLean", ForAll[{Typed[r, Integers], Typed[m, NonNegativeIntegers]}, "integerToLean"["integerSubtraction"[r, "integerOfNatural"[m]]] == "Int.sub"["integerToLean"[r], "Int.ofNat"[m]]],
    {Typed[r, Integers], Typed[m, NonNegativeIntegers]},
    "integerToLeanSubtraction"[r, "integerOfNatural"[m]], "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.sub"["integerToLean"[r], z]], "integerToLeanOfNatural"[m]]
];
With[{
    square = Unevaluated["integerMultiplication"["integerSubtraction"[r, "integerOfNatural"[2]], "integerPower"[n, 2]]],
    linear = Unevaluated["integerMultiplication"["integerNegation"["integerSubtraction"[r, "integerOfNatural"[4]]], n]],
    leanSquare = Unevaluated["Int.mul"["Int.sub"["integerToLean"[r], "Int.ofNat"[2]], "Int.pow"["integerToLean"[n], 2]]],
    leanLinear = Unevaluated["Int.mul"["Int.neg"["Int.sub"["integerToLean"[r], "Int.ofNat"[4]]], "integerToLean"[n]]]
},
proveChain["polygonalSquareToLean", ForAll[{Typed[r, Integers], Typed[n, Integers]}, "integerToLean"[square] == leanSquare], {Typed[r, Integers], Typed[n, Integers]},
    "integerToLeanMultiplication"["integerSubtraction"[r, "integerOfNatural"[2]], "integerPower"[n, 2]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"[z, "integerToLean"["integerPower"[n, 2]]]], "minusNaturalToLean"[r, 2]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"["Int.sub"["integerToLean"[r], "Int.ofNat"[2]], z]], "integerPowerMathlib"[n, 2]]
];
proveChain["polygonalLinearToLean", ForAll[{Typed[r, Integers], Typed[n, Integers]}, "integerToLean"[linear] == leanLinear], {Typed[r, Integers], Typed[n, Integers]},
    "integerToLeanMultiplication"["integerNegation"["integerSubtraction"[r, "integerOfNatural"[4]]], n],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"[z, "integerToLean"[n]]], "integerToLeanNegation"["integerSubtraction"[r, "integerOfNatural"[4]]]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"["Int.neg"[z], "integerToLean"[n]]], "minusNaturalToLean"[r, 4]]
];
proveChain["polygonalMathlib", ForAll[{Typed[r, Integers], Typed[n, Integers]}, "integerToLean"[PolygonalNumber[r, n]] == "TypeTheory.polygonal"["integerToLean"[r], "integerToLean"[n]]], {Typed[r, Integers], Typed[n, Integers]},
    "halfOfToLean"["integerAddition"[square, linear], "Int.add"[leanSquare, leanLinear], "equalityTransitivity"["integerToLeanAddition"[square, linear], "equalityTransitivity"[
        "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"[z, "integerToLean"[linear]]], "polygonalSquareToLean"[r, n]],
        "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"[leanSquare, z]], "polygonalLinearToLean"[r, n]]]]],
    "TypeTheory.polygonal_eq"["integerToLean"[r], "integerToLean"[n]]
]
];
