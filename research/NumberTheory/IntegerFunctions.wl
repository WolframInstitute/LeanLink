(* functions of TypeTheory's "NumberTheory" on the integers are Lean's and Mathlib's at the images of their arguments, for
   all integers, a zero divisor included: Quotient and Mod are Int.fdiv and Int.fmod. Needs IntegerConversion.wl and
   NaturalFunctions.wl in store. *)

With[{pairs = Unevaluated[CartesianProductType[NonNegativeIntegers, NonNegativeIntegers]]},
prove["normalPairFirst", ForAll[{Typed[x, Integers]}, "integerNormalPair"[x][[1]] == "Int.toNat"["integerToLean"[x]]],
    Function[{Typed[x, Integers]}, Construct[QuotientInduction, pairs, "integerRelation",
        Function[{Typed[u, Integers]}, "integerNormalPair"[u][[1]] == "Int.toNat"["integerToLean"[u]]],
        Function[{Typed[p, pairs]}, "TypeTheory.toNat_ofPair"[p[[1]], p[[2]]]], x]]
];
prove["normalPairSecond", ForAll[{Typed[x, Integers]}, "integerNormalPair"[x][[2]] == "Int.toNat"["Int.neg"["integerToLean"[x]]]],
    Function[{Typed[x, Integers]}, Construct[QuotientInduction, pairs, "integerRelation",
        Function[{Typed[u, Integers]}, "integerNormalPair"[u][[2]] == "Int.toNat"["Int.neg"["integerToLean"[u]]]],
        Function[{Typed[p, pairs]}, "TypeTheory.toNat_neg_ofPair"[p[[1]], p[[2]]]], x]]
]
];
prove["negativeToLean", ForAll[{Typed[n, NonNegativeIntegers]}, "integerToLean"["integerNegation"["integerOfNatural"[n]]] == "Int.neg"["Int.ofNat"[n]]],
    Function[{Typed[n, NonNegativeIntegers]}, "equalityTransitivity"["integerToLeanNegation"["integerOfNatural"[n]],
        "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.neg"[z]], "integerToLeanOfNatural"[n]]]]
];
prove["quotientOfPartsToLean",
    ForAll[{Typed[p, NonNegativeIntegers], Typed[q, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, "integerToLean"["integerQuotientOfParts"[p, q, n]] == "TypeTheory.quotientOfParts"[p, q, n]],
    Function[{Typed[p, NonNegativeIntegers], Typed[q, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[j, NonNegativeIntegers]}, "integerToLean"["integerQuotientOfParts"[p, j, n]] == "TypeTheory.quotientOfParts"[p, j, n]],
        "integerToLeanOfNatural"[Quotient[p, n]],
        Function[{Typed[j, NonNegativeIntegers], Typed[h, "integerToLean"["integerQuotientOfParts"[p, j, n]] == "TypeTheory.quotientOfParts"[p, j, n]]}, "negativeToLean"[Quotient[j, n] + 1]],
        q
    ]]
];
(* integerQuotient as a function of the parts of both arguments *)
define["quotientOfPairs", Typed[
    Function[{Typed[x, Integers], Typed[c, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[j, NonNegativeIntegers]}, Integers],
        InductiveRecursor[NonNegativeIntegers][
            Function[{Typed[j, NonNegativeIntegers]}, Integers],
            "integerOfNatural"[0],
            Function[{Typed[i, NonNegativeIntegers], Typed[r, Integers]}, "integerQuotientOfParts"["integerNormalPair"[x][[2]], "integerNormalPair"[x][[1]], i + 1]],
            d
        ],
        Function[{Typed[i, NonNegativeIntegers], Typed[r, Integers]}, "integerQuotientOfParts"["integerNormalPair"[x][[1]], "integerNormalPair"[x][[2]], i + 1]],
        c
    ]],
    TypeSpecifier[{Integers, NonNegativeIntegers, NonNegativeIntegers} -> Integers]
]];
prove["quotientOfPairsToLean",
    ForAll[{Typed[x, Integers], Typed[c, NonNegativeIntegers], Typed[d, NonNegativeIntegers]},
        "integerToLean"["quotientOfPairs"[x, c, d]] == "TypeTheory.integerQuotient"["integerNormalPair"[x][[1]], "integerNormalPair"[x][[2]], c, d]],
    Function[{Typed[x, Integers], Typed[c, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[j, NonNegativeIntegers]}, "integerToLean"["quotientOfPairs"[x, j, d]] == "TypeTheory.integerQuotient"["integerNormalPair"[x][[1]], "integerNormalPair"[x][[2]], j, d]],
        InductiveRecursor[NonNegativeIntegers][
            Function[{Typed[j, NonNegativeIntegers]}, "integerToLean"["quotientOfPairs"[x, 0, j]] == "TypeTheory.integerQuotient"["integerNormalPair"[x][[1]], "integerNormalPair"[x][[2]], 0, j]],
            "integerToLeanOfNatural"[0],
            Function[{Typed[i, NonNegativeIntegers], Typed[h, "integerToLean"["quotientOfPairs"[x, 0, i]] == "TypeTheory.integerQuotient"["integerNormalPair"[x][[1]], "integerNormalPair"[x][[2]], 0, i]]},
                "quotientOfPartsToLean"["integerNormalPair"[x][[2]], "integerNormalPair"[x][[1]], i + 1]],
            d
        ],
        Function[{Typed[i, NonNegativeIntegers], Typed[h, "integerToLean"["quotientOfPairs"[x, i, d]] == "TypeTheory.integerQuotient"["integerNormalPair"[x][[1]], "integerNormalPair"[x][[2]], i, d]]},
            "quotientOfPartsToLean"["integerNormalPair"[x][[1]], "integerNormalPair"[x][[2]], i + 1]],
        c
    ]]
];
proveChain["integerQuotientMathlib", ForAll[{Typed[x, Integers], Typed[y, Integers]}, "integerToLean"[Quotient[x, y]] == "Int.fdiv"["integerToLean"[x], "integerToLean"[y]]], {Typed[x, Integers], Typed[y, Integers]},
    "quotientOfPairsToLean"[x, "integerNormalPair"[y][[1]], "integerNormalPair"[y][[2]]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.integerQuotient"[z, "integerNormalPair"[x][[2]], "integerNormalPair"[y][[1]], "integerNormalPair"[y][[2]]]], "normalPairFirst"[x]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.integerQuotient"["Int.toNat"["integerToLean"[x]], z, "integerNormalPair"[y][[1]], "integerNormalPair"[y][[2]]]], "normalPairSecond"[x]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.integerQuotient"["Int.toNat"["integerToLean"[x]], "Int.toNat"["Int.neg"["integerToLean"[x]]], z, "integerNormalPair"[y][[2]]]], "normalPairFirst"[y]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.integerQuotient"["Int.toNat"["integerToLean"[x]], "Int.toNat"["Int.neg"["integerToLean"[x]]], "Int.toNat"["integerToLean"[y]], z]], "normalPairSecond"[y]],
    "TypeTheory.integerQuotient_eq"["integerToLean"[x], "integerToLean"[y]]
];
proveChain["integerModMathlib", ForAll[{Typed[x, Integers], Typed[y, Integers]}, "integerToLean"[Mod[x, y]] == "Int.fmod"["integerToLean"[x], "integerToLean"[y]]], {Typed[x, Integers], Typed[y, Integers]},
    "integerToLeanSubtraction"[x, "integerMultiplication"[y, Quotient[x, y]]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.sub"["integerToLean"[x], z]], "integerToLeanMultiplication"[y, Quotient[x, y]]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.sub"["integerToLean"[x], "Int.mul"["integerToLean"[y], z]]], "integerQuotientMathlib"[x, y]],
    "TypeTheory.integerMod_eq"["integerToLean"[x], "integerToLean"[y]]
];
(* a remainder by a natural number is a natural number where its image is *)
prove["remainderToLean", ForAll[{Typed[x, Integers], Typed[y, Integers], Typed[r, NonNegativeIntegers]},
        Implies[Mod[x, y] == "integerOfNatural"[r], "Int.fmod"["integerToLean"[x], "integerToLean"[y]] == "Int.ofNat"[r]]],
    Function[{Typed[x, Integers], Typed[y, Integers], Typed[r, NonNegativeIntegers], Typed[h, Mod[x, y] == "integerOfNatural"[r]]},
        "equalityTransitivity"["equalitySymmetry"["integerModMathlib"[x, y]],
            "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, Integers]}, "integerToLean"[z]], h], "integerToLeanOfNatural"[r]]]]
];
prove["remainderFromLean", ForAll[{Typed[x, Integers], Typed[y, Integers], Typed[r, NonNegativeIntegers]},
        Implies["Int.fmod"["integerToLean"[x], "integerToLean"[y]] == "Int.ofNat"[r], Mod[x, y] == "integerOfNatural"[r]]],
    Function[{Typed[x, Integers], Typed[y, Integers], Typed[r, NonNegativeIntegers], Typed[h, "Int.fmod"["integerToLean"[x], "integerToLean"[y]] == "Int.ofNat"[r]]},
        "integerToLeanInjective"[Mod[x, y], "integerOfNatural"[r],
            "equalityTransitivity"["integerModMathlib"[x, y], "equalityTransitivity"[h, "equalitySymmetry"["integerToLeanOfNatural"[r]]]]]]
];
prove["integerDivisibleMathlib", ForAll[{Typed[x, Integers], Typed[y, Integers]}, Equivalent[Divisible[x, y], Construct["Dvd.dvd", "Int", "Int.instDvd", "integerToLean"[y], "integerToLean"[x]]]],
    Function[{Typed[x, Integers], Typed[y, Integers]}, "equivalentIntroduction"[
        Function[{Typed[h, Divisible[x, y]]}, "TypeTheory.integerDivisible_of"["integerToLean"[x], "integerToLean"[y], "remainderToLean"[x, y, 0, h]]],
        Function[{Typed[h, Construct["Dvd.dvd", "Int", "Int.instDvd", "integerToLean"[y], "integerToLean"[x]]]},
            "remainderFromLean"[x, y, 0, "TypeTheory.integerDivisible_to"["integerToLean"[x], "integerToLean"[y], h]]]
    ]]
];
Scan[
    Function[row, With[{name = row[[1]], own = row[[2]], lean = row[[3]], of = row[[4]], to = row[[5]], r = row[[6]]},
        prove[name, ForAll[{Typed[x, Integers]}, Equivalent[own[x], lean["integerToLean"[x]]]],
            Function[{Typed[x, Integers]}, "equivalentIntroduction"[
                Function[{Typed[h, own[x]]}, of["integerToLean"[x], "equalityTransitivity"[
                    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.fmod"["integerToLean"[x], z]], "equalitySymmetry"["integerToLeanOfNatural"[2]]],
                    "remainderToLean"[x, "integerOfNatural"[2], r, h]]]],
                Function[{Typed[h, lean["integerToLean"[x]]]}, "remainderFromLean"[x, "integerOfNatural"[2], r, "equalityTransitivity"[
                    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.fmod"["integerToLean"[x], z]], "integerToLeanOfNatural"[2]],
                    to["integerToLean"[x], h]]]]
            ]]]
    ]],
    {
        {"evenMathlib", EvenQ, "TypeTheory.Even", "TypeTheory.even_of", "TypeTheory.even_to", 0},
        {"oddMathlib", OddQ, "TypeTheory.Odd", "TypeTheory.odd_of", "TypeTheory.odd_to", 1}
    }
];
prove["absoluteMathlib", ForAll[{Typed[x, Integers]}, "integerAbsoluteNatural"[x] == "Int.natAbs"["integerToLean"[x]]],
    Function[{Typed[x, Integers]}, "equalityTransitivity"[
        "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, z + "integerNormalPair"[x][[2]]], "normalPairFirst"[x]],
        "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Int.toNat"["integerToLean"[x]] + z], "normalPairSecond"[x]],
            "TypeTheory.natAbs_eq"["integerToLean"[x]]]]]
];
proveChain["integerGCDMathlib", ForAll[{Typed[x, Integers], Typed[y, Integers]}, GCD[x, y] == "Int.gcd"["integerToLean"[x], "integerToLean"[y]]], {Typed[x, Integers], Typed[y, Integers]},
    "gcdMathlib"["integerAbsoluteNatural"[x], "integerAbsoluteNatural"[y]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Nat.gcd"[z, "integerAbsoluteNatural"[y]]], "absoluteMathlib"[x]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Nat.gcd"["Int.natAbs"["integerToLean"[x]], z]], "absoluteMathlib"[y]],
    "TypeTheory.integerGCD_eq"["integerToLean"[x], "integerToLean"[y]]
];
proveChain["integerLCMMathlib", ForAll[{Typed[x, Integers], Typed[y, Integers]}, LCM[x, y] == "Int.lcm"["integerToLean"[x], "integerToLean"[y]]],
    {Typed[x, Integers], Typed[y, Integers]},
    "lcmMathlib"["integerAbsoluteNatural"[x], "integerAbsoluteNatural"[y]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Nat.lcm"[z, "integerAbsoluteNatural"[y]]], "absoluteMathlib"[x]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Nat.lcm"["Int.natAbs"["integerToLean"[x]], z]], "absoluteMathlib"[y]],
    "TypeTheory.integerLCM_eq"["integerToLean"[x], "integerToLean"[y]]
];
proveChain["integerEulerPhiMathlib", ForAll[{Typed[x, Integers]}, EulerPhi[x] == "Nat.totient"["Int.natAbs"["integerToLean"[x]]]],
    {Typed[x, Integers]},
    "eulerPhiMathlib"["integerAbsoluteNatural"[x]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Nat.totient"[z]], "absoluteMathlib"[x]]
];
prove["integerPrimeMathlib", ForAll[{Typed[x, Integers]}, Equivalent[PrimeQ[x], "TypeTheory.integerPrime"["integerToLean"[x]]]],
    Function[{Typed[x, Integers]}, "equivalentTransitivity"[
        Construct["equalitySubstitution", NonNegativeIntegers, Function[{Typed[z, NonNegativeIntegers]}, Equivalent[PrimeQ["integerAbsoluteNatural"[x]], "Nat.Prime"[z]]],
            "integerAbsoluteNatural"[x], "Int.natAbs"["integerToLean"[x]], "absoluteMathlib"[x], "primeMathlib"["integerAbsoluteNatural"[x]]],
        "TypeTheory.integerPrime_iff"["integerToLean"[x]]]]
];
prove["integerCoprimeMathlib", ForAll[{Typed[x, Integers], Typed[y, Integers]}, Equivalent[CoprimeQ[x, y], "TypeTheory.integerCoprime"["integerToLean"[x], "integerToLean"[y]]]],
    Function[{Typed[x, Integers], Typed[y, Integers]}, "equivalentTransitivity"[
        Construct["equalitySubstitution", NonNegativeIntegers, Function[{Typed[z, NonNegativeIntegers]}, Equivalent[CoprimeQ["integerAbsoluteNatural"[x], "integerAbsoluteNatural"[y]], "Nat.Coprime"["Int.natAbs"["integerToLean"[x]], z]]],
            "integerAbsoluteNatural"[y], "Int.natAbs"["integerToLean"[y]], "absoluteMathlib"[y],
            Construct["equalitySubstitution", NonNegativeIntegers, Function[{Typed[z, NonNegativeIntegers]}, Equivalent[CoprimeQ["integerAbsoluteNatural"[x], "integerAbsoluteNatural"[y]], "Nat.Coprime"[z, "integerAbsoluteNatural"[y]]]],
                "integerAbsoluteNatural"[x], "Int.natAbs"["integerToLean"[x]], "absoluteMathlib"[x], "coprimeMathlib"["integerAbsoluteNatural"[x], "integerAbsoluteNatural"[y]]]],
        "TypeTheory.integerCoprime_iff"["integerToLean"[x], "integerToLean"[y]]]]
];
prove["integerPowerMathlib", ForAll[{Typed[x, Integers], Typed[n, NonNegativeIntegers]}, "integerToLean"["integerPower"[x, n]] == "Int.pow"["integerToLean"[x], n]],
    Function[{Typed[x, Integers], Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, "integerToLean"["integerPower"[x, i]] == "Int.pow"["integerToLean"[x], i]],
        "equalityTransitivity"["integerToLeanOfNatural"[1], "equalitySymmetry"["TypeTheory.pow_zero"["integerToLean"[x]]]],
        Function[{Typed[i, NonNegativeIntegers], Typed[ih, "integerToLean"["integerPower"[x, i]] == "Int.pow"["integerToLean"[x], i]]}, "equalityTransitivity"[
            "integerToLeanMultiplication"["integerPower"[x, i], x],
            "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"[z, "integerToLean"[x]]], ih],
                "equalitySymmetry"["TypeTheory.pow_succ"["integerToLean"[x], i]]]]],
        n
    ]]
];
proveChain["integerPowerModMathlib",
    ForAll[{Typed[x, Integers], Typed[n, NonNegativeIntegers], Typed[y, Integers]}, "integerToLean"[PowerMod[x, n, y]] == "Int.fmod"["Int.pow"["integerToLean"[x], n], "integerToLean"[y]]],
    {Typed[x, Integers], Typed[n, NonNegativeIntegers], Typed[y, Integers]},
    "integerModMathlib"["integerPower"[x, n], y],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.fmod"[z, "integerToLean"[y]]], "integerPowerMathlib"[x, n]]
];

(* === the strict order, which TypeTheory decides, and the functions by cases on it === *)
prove["integerLessToLean", ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies["integerLess"[x, y], "TypeTheory.less"["integerToLean"[x], "integerToLean"[y]]]],
    Function[{Typed[x, Integers], Typed[y, Integers], Typed[h, "integerLess"[x, y]]}, "TypeTheory.less_of"["integerToLean"[x], "integerToLean"[y],
        Construct["equalitySubstitution", "Int", Function[{Typed[z, "Int"]}, "Int.le"[z, "integerToLean"[y]]],
            "integerToLean"["integerAddition"[x, "integerOfNatural"[1]]], "Int.add"["integerToLean"[x], "Int.ofNat"[1]],
            "equalityTransitivity"["integerToLeanAddition"[x, "integerOfNatural"[1]], "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"["integerToLean"[x], z]], "integerToLeanOfNatural"[1]]],
            "integerToLeanLessEqual"["integerAddition"[x, "integerOfNatural"[1]], y, h]]]]
];
prove["integerLessFromLean", ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies["TypeTheory.less"["integerToLean"[x], "integerToLean"[y]], "integerLess"[x, y]]],
    Function[{Typed[x, Integers], Typed[y, Integers], Typed[h, "TypeTheory.less"["integerToLean"[x], "integerToLean"[y]]]}, "integerFromLeanLessEqual"["integerAddition"[x, "integerOfNatural"[1]], y,
        Construct["equalitySubstitution", "Int", Function[{Typed[z, "Int"]}, "Int.le"[z, "integerToLean"[y]]],
            "Int.add"["integerToLean"[x], "Int.ofNat"[1]], "integerToLean"["integerAddition"[x, "integerOfNatural"[1]]],
            "equalitySymmetry"["equalityTransitivity"["integerToLeanAddition"[x, "integerOfNatural"[1]], "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"["integerToLean"[x], z]], "integerToLeanOfNatural"[1]]]],
            "TypeTheory.less_to"["integerToLean"[x], "integerToLean"[y], h]]]]
];
prove["lessZeroToLean", ForAll[{Typed[x, Integers]}, Equivalent["integerLess"[x, "integerOfNatural"[0]], "TypeTheory.less"["integerToLean"[x], "Int.ofNat"[0]]]],
    Function[{Typed[x, Integers]}, Construct["equalitySubstitution", "Int", Function[{Typed[z, "Int"]}, Equivalent["integerLess"[x, "integerOfNatural"[0]], "TypeTheory.less"["integerToLean"[x], z]]],
        "integerToLean"["integerOfNatural"[0]], "Int.ofNat"[0], "integerToLeanOfNatural"[0],
        "equivalentIntroduction"["integerLessToLean"[x, "integerOfNatural"[0]], "integerLessFromLean"[x, "integerOfNatural"[0]]]]]
];
(* the image of a value by cases, from its image in each case *)
prove["decisionToLean",
    ForAll[{TypedImplicit[p, TypeUniverse[0]], Typed[d, Decidable[p]], Typed[a, Integers], Typed[b, Integers], Typed[u, "Int"]},
        Implies[Implies[p, "integerToLean"[a] == u], Implies[Implies[Not[p], "integerToLean"[b] == u], "integerToLean"[Construct[If, Integers, p, d, a, b]] == u]]],
    Function[{TypedImplicit[p, TypeUniverse[0]], Typed[d, Decidable[p]], Typed[a, Integers], Typed[b, Integers], Typed[u, "Int"], Typed[f, Implies[p, "integerToLean"[a] == u]], Typed[g, Implies[Not[p], "integerToLean"[b] == u]]},
        InductiveRecursor[Decidable][Function[{Typed[e, Decidable[p]]}, "integerToLean"[Construct[If, Integers, p, e, a, b]] == u],
            Function[{Typed[h, Not[p]]}, g[h]], Function[{Typed[h, p]}, f[h]], d]]
];
prove["integerAbsMathlib", ForAll[{Typed[x, Integers]}, "integerToLean"[Abs[x]] == "TypeTheory.abs"["integerToLean"[x]]],
    Function[{Typed[x, Integers]}, "decisionToLean"["integerLessEqualDecidable"["integerAddition"[x, "integerOfNatural"[1]], "integerOfNatural"[0]], "integerNegation"[x], x, "TypeTheory.abs"["integerToLean"[x]],
        Function[{Typed[h, "integerLess"[x, "integerOfNatural"[0]]]}, "equalityTransitivity"["integerToLeanNegation"[x], "TypeTheory.abs_negative"["integerToLean"[x], "forward"["lessZeroToLean"[x], h]]]],
        Function[{Typed[h, Not["integerLess"[x, "integerOfNatural"[0]]]]}, "TypeTheory.abs_nonnegative"["integerToLean"[x],
            Function[{Typed[g, "TypeTheory.less"["integerToLean"[x], "Int.ofNat"[0]]]}, h["backward"["lessZeroToLean"[x], g]]]]]]]
];
prove["integerSignMathlib", ForAll[{Typed[x, Integers]}, "integerToLean"[Sign[x]] == "Int.sign"["integerToLean"[x]]],
    Function[{Typed[x, Integers]}, "decisionToLean"["integerLessEqualDecidable"["integerAddition"[x, "integerOfNatural"[1]], "integerOfNatural"[0]], "integerNegation"["integerOfNatural"[1]],
        If[x == "integerOfNatural"[0], "integerOfNatural"[0], "integerOfNatural"[1]], "Int.sign"["integerToLean"[x]],
        Function[{Typed[h, "integerLess"[x, "integerOfNatural"[0]]]}, "equalityTransitivity"["negativeToLean"[1], "TypeTheory.sign_negative"["integerToLean"[x], "forward"["lessZeroToLean"[x], h]]]],
        Function[{Typed[h, Not["integerLess"[x, "integerOfNatural"[0]]]]}, "decisionToLean"["integerEqualityDecidable"[x, "integerOfNatural"[0]], "integerOfNatural"[0], "integerOfNatural"[1], "Int.sign"["integerToLean"[x]],
            Function[{Typed[e, x == "integerOfNatural"[0]]}, "equalityTransitivity"["integerToLeanOfNatural"[0], "TypeTheory.sign_zero"["integerToLean"[x],
                "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, Integers]}, "integerToLean"[z]], e], "integerToLeanOfNatural"[0]]]]],
            Function[{Typed[e, Not[x == "integerOfNatural"[0]]]}, "equalityTransitivity"["integerToLeanOfNatural"[1], "TypeTheory.sign_positive"["integerToLean"[x],
                Function[{Typed[g, "TypeTheory.less"["integerToLean"[x], "Int.ofNat"[0]]]}, h["backward"["lessZeroToLean"[x], g]]],
                Function[{Typed[g, "integerToLean"[x] == "Int.ofNat"[0]]}, e["integerToLeanInjective"[x, "integerOfNatural"[0], "equalityTransitivity"[g, "equalitySymmetry"["integerToLeanOfNatural"[0]]]]]]]]]]]]]
];
