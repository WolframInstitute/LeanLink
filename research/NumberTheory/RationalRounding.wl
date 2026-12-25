(* The functions of a rational that TypeTheory defines by its order are Mathlib's: IntegerPart, FractionalPart, Round, Abs
   and Sign, and the harmonic numbers. Needs RationalFunctions.wl and CountingFunctions.wl in store. *)
With[{
    toLean = Unevaluated["TypeTheory.rationalLess"["rationalToLean"[x], "rationalToLean"[y]]],
    shifted = Unevaluated["rationalAddition"[x, "rationalOfPair"["pair"["integerOfNatural"[n + 1], d]]]],
    leanShifted = Unevaluated["Rat.add"["rationalToLean"[x], "RationalConversion.ofPair"["Int.ofNat"[n + 1], d]]]
},
prove["rationalLessToLean", ForAll[{Typed[x, Rationals], Typed[y, Rationals]}, Implies["rationalLess"[x, y], toLean]],
    Function[{Typed[x, Rationals], Typed[y, Rationals], Typed[h, "rationalLess"[x, y]]}, InductiveRecursor[Exists][
        Function[{Typed[w, "rationalLess"[x, y]]}, toLean],
        Function[{Typed[n, NonNegativeIntegers], Typed[k, Exists[{Typed[d, NonNegativeIntegers]}, y == shifted]]}, InductiveRecursor[Exists][
            Function[{Typed[w, Exists[{Typed[d, NonNegativeIntegers]}, y == shifted]]}, toLean],
            Function[{Typed[d, NonNegativeIntegers], Typed[e, y == shifted]}, "TypeTheory.rationalLess_of"["rationalToLean"[x], "rationalToLean"[y], n, d,
                "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, Rationals]}, "rationalToLean"[z]], e], "rationalToLeanShift"[x, n + 1, d]]]],
            k
        ]],
        h
    ]]
];
prove["rationalLessFromLean", ForAll[{Typed[x, Rationals], Typed[y, Rationals]}, Implies[toLean, "rationalLess"[x, y]]],
    Function[{Typed[x, Rationals], Typed[y, Rationals], Typed[h, toLean]}, InductiveRecursor[Exists][
        Function[{Typed[w, Exists[{Typed[n, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, "rationalToLean"[y] == leanShifted]]}, "rationalLess"[x, y]],
        Function[{Typed[n, NonNegativeIntegers], Typed[k, Exists[{Typed[d, NonNegativeIntegers]}, "rationalToLean"[y] == leanShifted]]}, InductiveRecursor[Exists][
            Function[{Typed[w, Exists[{Typed[d, NonNegativeIntegers]}, "rationalToLean"[y] == leanShifted]]}, "rationalLess"[x, y]],
            Function[{Typed[d, NonNegativeIntegers], Typed[e, "rationalToLean"[y] == leanShifted]}, "existsIntroduction"[n, "existsIntroduction"[d,
                "rationalToLeanInjective"[y, shifted, "equalityTransitivity"[e, "equalitySymmetry"["rationalToLeanShift"[x, n + 1, d]]]]]]],
            k
        ]],
        "TypeTheory.rationalLess_to"["rationalToLean"[x], "rationalToLean"[y], h]
    ]]
]
];
native["NumberTheory/RationalProducts.wl"];
(* the order of two rationals whose images are known *)
prove["orderToLean",
    ForAll[{Typed[x, Rationals], Typed[y, Rationals], Typed[u, "Rat"], Typed[v, "Rat"], Typed[f, "rationalToLean"[x] == u], Typed[g, "rationalToLean"[y] == v]},
        Equivalent["rationalLess"[x, y], "TypeTheory.rationalLess"[u, v]]],
    Function[{Typed[x, Rationals], Typed[y, Rationals], Typed[u, "Rat"], Typed[v, "Rat"], Typed[f, "rationalToLean"[x] == u], Typed[g, "rationalToLean"[y] == v]},
        Construct["equalitySubstitution", "Rat", Function[{Typed[z, "Rat"]}, Equivalent["rationalLess"[x, y], "TypeTheory.rationalLess"[u, z]]], "rationalToLean"[y], v, g,
            Construct["equalitySubstitution", "Rat", Function[{Typed[z, "Rat"]}, Equivalent["rationalLess"[x, y], "TypeTheory.rationalLess"[z, "rationalToLean"[y]]]], "rationalToLean"[x], u, f,
                "equivalentIntroduction"["rationalLessToLean"[x, y], "rationalLessFromLean"[x, y]]]]]
];
prove["contraposition", ForAll[{TypedImplicit[p, TypeUniverse[0]], TypedImplicit[q, TypeUniverse[0]]}, Implies[Equivalent[p, q], Implies[Not[p], Not[q]]]],
    Function[{TypedImplicit[p, TypeUniverse[0]], TypedImplicit[q, TypeUniverse[0]], Typed[e, Equivalent[p, q]], Typed[h, Not[p]], Typed[g, q]}, h["backward"[e, g]]]
];
prove["rationalDecisionToLean",
    ForAll[{TypedImplicit[p, TypeUniverse[0]], Typed[d, Decidable[p]], Typed[a, Rationals], Typed[b, Rationals], Typed[u, "Rat"]},
        Implies[Implies[p, "rationalToLean"[a] == u], Implies[Implies[Not[p], "rationalToLean"[b] == u], "rationalToLean"[Construct[If, Rationals, p, d, a, b]] == u]]],
    Function[{TypedImplicit[p, TypeUniverse[0]], Typed[d, Decidable[p]], Typed[a, Rationals], Typed[b, Rationals], Typed[u, "Rat"], Typed[f, Implies[p, "rationalToLean"[a] == u]], Typed[g, Implies[Not[p], "rationalToLean"[b] == u]]},
        InductiveRecursor[Decidable][Function[{Typed[e, Decidable[p]]}, "rationalToLean"[Construct[If, Rationals, p, e, a, b]] == u],
            Function[{Typed[h, Not[p]]}, g[h]], Function[{Typed[h, p]}, f[h]], d]]
];
With[{zero = Unevaluated["rationalOfInteger"["integerOfNatural"[0]]], leanZero = Unevaluated["Rat.ofInt"["Int.ofNat"[0]]]},
prove["negativeRational", ForAll[{Typed[x, Rationals]}, Equivalent["rationalLess"[x, zero], "TypeTheory.rationalLess"["rationalToLean"[x], leanZero]]],
    Function[{Typed[x, Rationals]}, "orderToLean"[x, zero, "rationalToLean"[x], leanZero, "equalityReflexivity"["rationalToLean"[x]], "naturalToRat"[0]]]
];
prove["integerPartMathlib", ForAll[{Typed[x, Rationals]}, "integerToLean"[IntegerPart[x]] == "TypeTheory.truncate"["rationalToLean"[x]]],
    Function[{Typed[x, Rationals]}, "decisionToLean"["rationalLessDecidable"[x, zero], Ceiling[x], Floor[x], "TypeTheory.truncate"["rationalToLean"[x]],
        Function[{Typed[h, "rationalLess"[x, zero]]}, "equalityTransitivity"["ceilingMathlib"[x], "TypeTheory.truncate_negative"["rationalToLean"[x], "forward"["negativeRational"[x], h]]]],
        Function[{Typed[h, Not["rationalLess"[x, zero]]]}, "equalityTransitivity"["floorMathlib"[x], "TypeTheory.truncate_nonnegative"["rationalToLean"[x], "contraposition"["negativeRational"[x], h]]]]]]
];
prove["rationalAbsMathlib", ForAll[{Typed[x, Rationals]}, "rationalToLean"[Abs[x]] == "TypeTheory.rationalAbs"["rationalToLean"[x]]],
    Function[{Typed[x, Rationals]}, "rationalDecisionToLean"["rationalLessDecidable"[x, zero], "rationalNegation"[x], x, "TypeTheory.rationalAbs"["rationalToLean"[x]],
        Function[{Typed[h, "rationalLess"[x, zero]]}, "equalityTransitivity"["rationalToLeanNegation"[x], "TypeTheory.rationalAbs_negative"["rationalToLean"[x], "forward"["negativeRational"[x], h]]]],
        Function[{Typed[h, Not["rationalLess"[x, zero]]]}, "TypeTheory.rationalAbs_nonnegative"["rationalToLean"[x], "contraposition"["negativeRational"[x], h]]]]]
];
prove["rationalSignMathlib", ForAll[{Typed[x, Rationals]}, "integerToLean"[Sign[x]] == "TypeTheory.rationalSign"["rationalToLean"[x]]],
    Function[{Typed[x, Rationals]}, "decisionToLean"["rationalLessDecidable"[x, zero], "integerNegation"["integerOfNatural"[1]], If[x == zero, "integerOfNatural"[0], "integerOfNatural"[1]],
        "TypeTheory.rationalSign"["rationalToLean"[x]],
        Function[{Typed[h, "rationalLess"[x, zero]]}, "equalityTransitivity"["negativeToLean"[1], "TypeTheory.rationalSign_negative"["rationalToLean"[x], "forward"["negativeRational"[x], h]]]],
        Function[{Typed[h, Not["rationalLess"[x, zero]]]}, "decisionToLean"["rationalEqualityDecidable"[x, zero], "integerOfNatural"[0], "integerOfNatural"[1], "TypeTheory.rationalSign"["rationalToLean"[x]],
            Function[{Typed[e, x == zero]}, "equalityTransitivity"["integerToLeanOfNatural"[0], "TypeTheory.rationalSign_zero"["rationalToLean"[x],
                "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, Rationals]}, "rationalToLean"[z]], e], "naturalToRat"[0]]]]],
            Function[{Typed[e, Not[x == zero]]}, "equalityTransitivity"["integerToLeanOfNatural"[1], "TypeTheory.rationalSign_positive"["rationalToLean"[x], "contraposition"["negativeRational"[x], h],
                Function[{Typed[g, "rationalToLean"[x] == leanZero]}, e["rationalToLeanInjective"[x, zero, "equalityTransitivity"[g, "equalitySymmetry"["naturalToRat"[0]]]]]]]]]]]]]
]
];
(* x minus an integer *)
proveChain["rationalLessInteger",
    ForAll[{Typed[x, Rationals], Typed[y, Integers], Typed[u, "Int"], Typed[h, "integerToLean"[y] == u]},
        "rationalToLean"["rationalSubtraction"[x, "rationalOfInteger"[y]]] == "Rat.sub"["rationalToLean"[x], "Rat.ofInt"[u]]],
    {Typed[x, Rationals], Typed[y, Integers], Typed[u, "Int"], Typed[h, "integerToLean"[y] == u]},
    "rationalToLeanAddition"[x, "rationalNegation"["rationalOfInteger"[y]]],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.add"["rationalToLean"[x], z]], "rationalToLeanNegation"["rationalOfInteger"[y]]],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.add"["rationalToLean"[x], "Rat.neg"[z]]], "rationalToLeanOfInteger"[y]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Rat.add"["rationalToLean"[x], "Rat.neg"["Rat.ofInt"[z]]]], h],
    "equalitySymmetry"["TypeTheory.rationalSub_eq"["rationalToLean"[x], "Rat.ofInt"[u]]]
];
proveChain["fractionalPartMathlib", ForAll[{Typed[x, Rationals]}, "rationalToLean"[FractionalPart[x]] == "TypeTheory.fractional"["rationalToLean"[x]]], {Typed[x, Rationals]},
    "rationalLessInteger"[x, IntegerPart[x], "TypeTheory.truncate"["rationalToLean"[x]], "integerPartMathlib"[x]],
    "TypeTheory.fractional_eq"["rationalToLean"[x]]
];
With[{half = Unevaluated["rationalMultiplication"["rationalOfInteger"["integerOfNatural"[1]], "rationalInverse"["rationalOfInteger"["integerOfNatural"[2]]]]], excess = Unevaluated["rationalSubtraction"[x, "rationalOfInteger"[Floor[x]]]], q = Unevaluated["rationalToLean"[x]]},
proveChain["halfToLean", "rationalToLean"[half] == "TypeTheory.half", {},
    "rationalToLeanMultiplication"["rationalOfInteger"["integerOfNatural"[1]], "rationalInverse"["rationalOfInteger"["integerOfNatural"[2]]]],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.mul"[z, "rationalToLean"["rationalInverse"["rationalOfInteger"["integerOfNatural"[2]]]]]], "naturalToRat"[1]],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.mul"["Rat.ofInt"["Int.ofNat"[1]], z]], "rationalToLeanInverse"["rationalOfInteger"["integerOfNatural"[2]]]],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.mul"["Rat.ofInt"["Int.ofNat"[1]], "Rat.inv"[z]]], "naturalToRat"[2]]
];
prove["belowHalf", ForAll[{Typed[x, Rationals]}, Equivalent["rationalLess"[excess, half], "TypeTheory.rationalLess"["TypeTheory.excess"[q], "TypeTheory.half"]]],
    Function[{Typed[x, Rationals]}, "orderToLean"[excess, half, "TypeTheory.excess"[q], "TypeTheory.half", "rationalLessInteger"[x, Floor[x], "TypeTheory.floor"[q], "floorMathlib"[x]], "halfToLean"]]
];
prove["aboveHalf", ForAll[{Typed[x, Rationals]}, Equivalent["rationalLess"[half, excess], "TypeTheory.rationalLess"["TypeTheory.half", "TypeTheory.excess"[q]]]],
    Function[{Typed[x, Rationals]}, "orderToLean"[half, excess, "TypeTheory.half", "TypeTheory.excess"[q], "halfToLean", "rationalLessInteger"[x, Floor[x], "TypeTheory.floor"[q], "floorMathlib"[x]]]]
];
proveChain["nextFloorToLean", ForAll[{Typed[x, Rationals]}, "integerToLean"["integerAddition"[Floor[x], "integerOfNatural"[1]]] == "Int.add"["TypeTheory.floor"[q], "Int.ofNat"[1]]], {Typed[x, Rationals]},
    "integerToLeanShift"[Floor[x], 1], "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"[z, "Int.ofNat"[1]]], "floorMathlib"[x]]
];
proveChain["floorParityToLean", ForAll[{Typed[x, Rationals]}, "integerToLean"["integerMod"[Floor[x], "integerOfNatural"[2]]] == "Int.fmod"["TypeTheory.floor"[q], "Int.ofNat"[2]]], {Typed[x, Rationals]},
    "integerModMathlib"[Floor[x], "integerOfNatural"[2]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.fmod"[z, "integerToLean"["integerOfNatural"[2]]]], "floorMathlib"[x]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.fmod"["TypeTheory.floor"[q], z]], "integerToLeanOfNatural"[2]]
];
With[{next = Unevaluated["integerAddition"[Floor[x], "integerOfNatural"[1]]], even = Unevaluated["integerMod"[Floor[x], "integerOfNatural"[2]] == "integerOfNatural"[0]], target = Unevaluated["TypeTheory.roundEven"[q]]},
prove["roundMathlib", ForAll[{Typed[x, Rationals]}, "integerToLean"[Round[x]] == target],
    Function[{Typed[x, Rationals]}, "decisionToLean"["rationalLessDecidable"[excess, half], Floor[x], If["rationalLess"[half, excess], next, If[even, Floor[x], next]], target,
        Function[{Typed[h, "rationalLess"[excess, half]]}, "equalityTransitivity"["floorMathlib"[x], "TypeTheory.round_below"[q, "forward"["belowHalf"[x], h]]]],
        Function[{Typed[h, Not["rationalLess"[excess, half]]]}, "decisionToLean"["rationalLessDecidable"[half, excess], next, If[even, Floor[x], next], target,
            Function[{Typed[g, "rationalLess"[half, excess]]}, "equalityTransitivity"["nextFloorToLean"[x], "TypeTheory.round_above"[q, "forward"["aboveHalf"[x], g]]]],
            Function[{Typed[g, Not["rationalLess"[half, excess]]]}, "decisionToLean"["integerEqualityDecidable"["integerMod"[Floor[x], "integerOfNatural"[2]], "integerOfNatural"[0]], Floor[x], next, target,
                Function[{Typed[e, even]}, "equalityTransitivity"["floorMathlib"[x],
                    "TypeTheory.round_even"[q, "contraposition"["belowHalf"[x], h], "contraposition"["aboveHalf"[x], g],
                        "equalityTransitivity"["equalitySymmetry"["floorParityToLean"[x]], "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, Integers]}, "integerToLean"[z]], e], "integerToLeanOfNatural"[0]]]]]],
                Function[{Typed[e, Not[even]]}, "equalityTransitivity"["nextFloorToLean"[x],
                    "TypeTheory.round_odd"[q, "contraposition"["belowHalf"[x], h], "contraposition"["aboveHalf"[x], g],
                        Function[{Typed[k, "Int.fmod"["TypeTheory.floor"[q], "Int.ofNat"[2]] == "Int.ofNat"[0]]},
                            e["integerToLeanInjective"["integerMod"[Floor[x], "integerOfNatural"[2]], "integerOfNatural"[0], "equalityTransitivity"["floorParityToLean"[x], "equalityTransitivity"[k, "equalitySymmetry"["integerToLeanOfNatural"[0]]]]]]]]]]]]]]]]
]
]
];

(* === the harmonic numbers === *)
prove["rationalPowerToLean", ForAll[{Typed[x, Rationals], Typed[n, NonNegativeIntegers]}, "rationalToLean"["rationalPower"[x, n]] == "TypeTheory.rationalPower"["rationalToLean"[x], n]],
    Function[{Typed[x, Rationals], Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[j, NonNegativeIntegers]}, "rationalToLean"["rationalPower"[x, j]] == "TypeTheory.rationalPower"["rationalToLean"[x], j]],
        "equalityTransitivity"["naturalToRat"[1], "TypeTheory.rationalPower_zero"["rationalToLean"[x]]],
        Function[{Typed[k, NonNegativeIntegers], Typed[ih, "rationalToLean"["rationalPower"[x, k]] == "TypeTheory.rationalPower"["rationalToLean"[x], k]]},
            "equalityTransitivity"["rationalToLeanMultiplication"["rationalPower"[x, k], x],
                "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.mul"[z, "rationalToLean"[x]]], ih], "TypeTheory.rationalPower_succ"["rationalToLean"[x], k]]]],
        n
    ]]
];
With[{one = Unevaluated["rationalOfInteger"["integerOfNatural"[1]]], leanOne = Unevaluated["Rat.ofInt"["Int.ofNat"[1]]]},
(* s + 1 * y^-1, where the images of s and y are known *)
proveChain["harmonicTermToLean",
    ForAll[{Typed[s, Rationals], Typed[y, Rationals], Typed[u, "Rat"], Typed[v, "Rat"], Typed[f, "rationalToLean"[s] == u], Typed[g, "rationalToLean"[y] == v]},
        "rationalToLean"["rationalAddition"[s, "rationalMultiplication"[one, "rationalInverse"[y]]]] == "Rat.add"[u, "Rat.mul"[leanOne, "Rat.inv"[v]]]],
    {Typed[s, Rationals], Typed[y, Rationals], Typed[u, "Rat"], Typed[v, "Rat"], Typed[f, "rationalToLean"[s] == u], Typed[g, "rationalToLean"[y] == v]},
    "rationalToLeanAddition"[s, "rationalMultiplication"[one, "rationalInverse"[y]]],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.add"[z, "rationalToLean"["rationalMultiplication"[one, "rationalInverse"[y]]]]], f],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.add"[u, z]], "rationalToLeanMultiplication"[one, "rationalInverse"[y]]],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.add"[u, "Rat.mul"[z, "rationalToLean"["rationalInverse"[y]]]]], "naturalToRat"[1]],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.add"[u, "Rat.mul"[leanOne, z]]], "rationalToLeanInverse"[y]],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.add"[u, "Rat.mul"[leanOne, "Rat.inv"[z]]]], g]
];
proveChain["nextToRat", ForAll[{Typed[k, NonNegativeIntegers]}, "rationalToLean"["rationalAddition"["rationalOfInteger"["integerOfNatural"[k]], one]] == "Rat.add"["Rat.ofInt"["Int.ofNat"[k]], leanOne]],
    {Typed[k, NonNegativeIntegers]},
    "rationalToLeanAddition"["rationalOfInteger"["integerOfNatural"[k]], one],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.add"[z, "rationalToLean"[one]]], "naturalToRat"[k]],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.add"["Rat.ofInt"["Int.ofNat"[k]], z]], "naturalToRat"[1]]
];
prove["harmonicMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, "rationalToLean"[HarmonicNumber[n]] == "harmonic"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[j, NonNegativeIntegers]}, "rationalToLean"[HarmonicNumber[j]] == "harmonic"[j]],
        "equalityTransitivity"["naturalToRat"[0], "TypeTheory.harmonic_zero_eq"],
        Function[{Typed[k, NonNegativeIntegers], Typed[ih, "rationalToLean"[HarmonicNumber[k]] == "harmonic"[k]]}, "equalityTransitivity"[
            "harmonicTermToLean"[HarmonicNumber[k], "rationalAddition"["rationalOfInteger"["integerOfNatural"[k]], one], "harmonic"[k], "Rat.add"["Rat.ofInt"["Int.ofNat"[k]], leanOne], ih, "nextToRat"[k]],
            "TypeTheory.harmonic_term"[k]]],
        n
    ]]
];
prove["harmonicOfOrderMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[r, NonNegativeIntegers]}, "rationalToLean"[HarmonicNumber[n, r]] == "TypeTheory.harmonicOfOrder"[n, r]],
    Function[{Typed[n, NonNegativeIntegers], Typed[r, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[j, NonNegativeIntegers]}, "rationalToLean"[HarmonicNumber[j, r]] == "TypeTheory.harmonicOfOrder"[j, r]],
        "equalityTransitivity"["naturalToRat"[0], "TypeTheory.harmonicOfOrder_zero"[r]],
        Function[{Typed[k, NonNegativeIntegers], Typed[ih, "rationalToLean"[HarmonicNumber[k, r]] == "TypeTheory.harmonicOfOrder"[k, r]]}, With[{next = "rationalAddition"["rationalOfInteger"["integerOfNatural"[k]], one]}, "equalityTransitivity"[
            "harmonicTermToLean"[HarmonicNumber[k, r], "rationalPower"[next, r], "TypeTheory.harmonicOfOrder"[k, r], "TypeTheory.rationalPower"["Rat.add"["Rat.ofInt"["Int.ofNat"[k]], leanOne], r], ih,
                "equalityTransitivity"["rationalPowerToLean"[next, r], "equalityCongruence"[Function[{Typed[z, "Rat"]}, "TypeTheory.rationalPower"[z, r]], "nextToRat"[k]]]],
            "TypeTheory.harmonicOfOrder_term"[k, r]]]],
        n
    ]]
]
];
