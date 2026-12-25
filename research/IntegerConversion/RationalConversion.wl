(* The conversion between TypeTheory's Rationals and Lean's Rat, after IntegerConversion.wl's; the store has the facts of
   RationalConversion.lean *)
With[{pairs = Unevaluated[CartesianProductType[Integers, NonNegativeIntegers]]},
prove["integerToLeanScaled", ForAll[{Typed[x, Integers], Typed[n, NonNegativeIntegers]}, "integerToLean"["integerMultiplication"[x, "integerOfNatural"[n]]] == "Int.mul"["integerToLean"[x], "Int.ofNat"[n]]],
    Function[{Typed[x, Integers], Typed[n, NonNegativeIntegers]}, "equalityTransitivity"[
        "integerToLeanMultiplication"[x, "integerOfNatural"[n]],
        "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"["integerToLean"[x], z]], "integerToLeanOfNatural"[n]]
    ]]
];
prove["rationalToLeanRespects",
    ForAll[{Typed[p, pairs], Typed[q, pairs]}, Implies["rationalRelation"[p, q],
        "RationalConversion.ofPair"["integerToLean"[p[[1]]], p[[2]]] == "RationalConversion.ofPair"["integerToLean"[q[[1]]], q[[2]]]]],
    Function[{Typed[p, pairs], Typed[q, pairs], Typed[e, "rationalRelation"[p, q]]}, "RationalConversion.respects"["integerToLean"[p[[1]]], "integerToLean"[q[[1]]], p[[2]], q[[2]],
        "equalityTransitivity"["equalitySymmetry"["integerToLeanScaled"[p[[1]], q[[2]] + 1]],
            "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, Integers]}, "integerToLean"[z]], e], "integerToLeanScaled"[q[[1]], p[[2]] + 1]]]]]
];
define["rationalToLean", Typed[
    Function[{Typed[x, Rationals]}, QuotientLift[
        Function[{Typed[p, pairs]}, "RationalConversion.ofPair"["integerToLean"[p[[1]]], p[[2]]]],
        Function[{Typed[p, pairs], Typed[q, pairs], Typed[e, "rationalRelation"[p, q]]}, "rationalToLeanRespects"[p, q, e]],
        x
    ]],
    TypeSpecifier[{Rationals} -> "Rat"]
]];
define["rationalFromLean", Typed[
    Function[{Typed[z, "Rat"]}, "rationalOfPair"["pair"["integerFromLean"["Rat.num"[z]], Subtract["Rat.den"[z], 1]]]],
    TypeSpecifier[{"Rat"} -> Rationals]
]];
prove["rationalToLeanFromLean", ForAll[{Typed[z, "Rat"]}, "rationalToLean"["rationalFromLean"[z]] == z],
    Function[{Typed[z, "Rat"]}, "equalityTransitivity"[
        "equalityCongruence"[Function[{Typed[i, "Int"]}, "RationalConversion.ofPair"[i, Subtract["Rat.den"[z], 1]]], "integerToLeanFromLean"["Rat.num"[z]]],
        "RationalConversion.ofRat"[z]
    ]]
];
prove["rationalToLeanInjective", ForAll[{Typed[x, Rationals], Typed[y, Rationals]}, Implies["rationalToLean"[x] == "rationalToLean"[y], x == y]],
    Function[{Typed[x, Rationals], Typed[y, Rationals]}, Construct[QuotientInduction, pairs, "rationalRelation",
        Function[{Typed[u, Rationals]}, Implies["rationalToLean"[u] == "rationalToLean"[y], u == y]],
        Function[{Typed[p, pairs]}, Construct[QuotientInduction, pairs, "rationalRelation",
            Function[{Typed[v, Rationals]}, Implies["rationalToLean"["rationalOfPair"[p]] == "rationalToLean"[v], "rationalOfPair"[p] == v]],
            Function[{Typed[q, pairs], Typed[h, "rationalToLean"["rationalOfPair"[p]] == "rationalToLean"["rationalOfPair"[q]]]},
                "quotientSoundness"[Typed[
                    "integerToLeanInjective"["integerMultiplication"[p[[1]], "integerOfNatural"[q[[2]] + 1]], "integerMultiplication"[q[[1]], "integerOfNatural"[p[[2]] + 1]],
                        "equalityTransitivity"["integerToLeanScaled"[p[[1]], q[[2]] + 1],
                            "equalityTransitivity"["RationalConversion.injective"["integerToLean"[p[[1]]], "integerToLean"[q[[1]]], p[[2]], q[[2]], h], "equalitySymmetry"["integerToLeanScaled"[q[[1]], p[[2]] + 1]]]]],
                    "rationalRelation"[p, q]
                ]]],
            y
        ]],
        x
    ]]
];
prove["rationalFromLeanToLean", ForAll[{Typed[x, Rationals]}, "rationalFromLean"["rationalToLean"[x]] == x],
    Function[{Typed[x, Rationals]}, "rationalToLeanInjective"["rationalFromLean"["rationalToLean"[x]], x, "rationalToLeanFromLean"["rationalToLean"[x]]]]
];

(* === the structure === *)
prove["rationalToLeanOfInteger", ForAll[{Typed[x, Integers]}, "rationalToLean"["rationalOfInteger"[x]] == "Rat.ofInt"["integerToLean"[x]]],
    Function[{Typed[x, Integers]}, "RationalConversion.ofInt"["integerToLean"[x]]]];
prove["rationalToLeanNegation", ForAll[{Typed[x, Rationals]}, "rationalToLean"["rationalNegation"[x]] == "Rat.neg"["rationalToLean"[x]]],
    Function[{Typed[x, Rationals]}, Construct[QuotientInduction, pairs, "rationalRelation",
        Function[{Typed[u, Rationals]}, "rationalToLean"["rationalNegation"[u]] == "Rat.neg"["rationalToLean"[u]]],
        Function[{Typed[p, pairs]}, "equalityTransitivity"[
            "equalityCongruence"[Function[{Typed[i, "Int"]}, "RationalConversion.ofPair"[i, p[[2]]]], "integerToLeanNegation"[p[[1]]]],
            "RationalConversion.neg"["integerToLean"[p[[1]]], p[[2]]]
        ]],
        x
    ]]
];
prove["integerToLeanCross",
    ForAll[{Typed[x, Integers], Typed[y, Integers], Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]},
        "integerToLean"["integerAddition"["integerMultiplication"[x, "integerOfNatural"[m]], "integerMultiplication"[y, "integerOfNatural"[n]]]] ==
            "Int.add"["Int.mul"["integerToLean"[x], "Int.ofNat"[m]], "Int.mul"["integerToLean"[y], "Int.ofNat"[n]]]],
    Function[{Typed[x, Integers], Typed[y, Integers], Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, "equalityTransitivity"[
        "integerToLeanAddition"["integerMultiplication"[x, "integerOfNatural"[m]], "integerMultiplication"[y, "integerOfNatural"[n]]],
        "equalityTransitivity"[
            "equalityCongruence"[Function[{Typed[i, "Int"]}, "Int.add"[i, "integerToLean"["integerMultiplication"[y, "integerOfNatural"[n]]]]], "integerToLeanScaled"[x, m]],
            "equalityCongruence"[Function[{Typed[i, "Int"]}, "Int.add"["Int.mul"["integerToLean"[x], "Int.ofNat"[m]], i]], "integerToLeanScaled"[y, n]]
        ]
    ]]
];
prove["rationalToLeanAddition", ForAll[{Typed[x, Rationals], Typed[y, Rationals]}, "rationalToLean"["rationalAddition"[x, y]] == "Rat.add"["rationalToLean"[x], "rationalToLean"[y]]],
    Function[{Typed[x, Rationals], Typed[y, Rationals]}, Construct[QuotientInduction, pairs, "rationalRelation",
        Function[{Typed[u, Rationals]}, "rationalToLean"["rationalAddition"[u, y]] == "Rat.add"["rationalToLean"[u], "rationalToLean"[y]]],
        Function[{Typed[p, pairs]}, Construct[QuotientInduction, pairs, "rationalRelation",
            Function[{Typed[v, Rationals]}, "rationalToLean"["rationalAddition"["rationalOfPair"[p], v]] == "Rat.add"["rationalToLean"["rationalOfPair"[p]], "rationalToLean"[v]]],
            Function[{Typed[q, pairs]}, "equalityTransitivity"[
                "equalityCongruence"[Function[{Typed[i, "Int"]}, "RationalConversion.ofPair"[i, p[[2]] q[[2]] + p[[2]] + q[[2]]]], "integerToLeanCross"[p[[1]], q[[1]], q[[2]] + 1, p[[2]] + 1]],
                "RationalConversion.add"["integerToLean"[p[[1]]], "integerToLean"[q[[1]]], p[[2]], q[[2]]]
            ]],
            y
        ]],
        x
    ]]
];
prove["rationalToLeanMultiplication", ForAll[{Typed[x, Rationals], Typed[y, Rationals]}, "rationalToLean"["rationalMultiplication"[x, y]] == "Rat.mul"["rationalToLean"[x], "rationalToLean"[y]]],
    Function[{Typed[x, Rationals], Typed[y, Rationals]}, Construct[QuotientInduction, pairs, "rationalRelation",
        Function[{Typed[u, Rationals]}, "rationalToLean"["rationalMultiplication"[u, y]] == "Rat.mul"["rationalToLean"[u], "rationalToLean"[y]]],
        Function[{Typed[p, pairs]}, Construct[QuotientInduction, pairs, "rationalRelation",
            Function[{Typed[v, Rationals]}, "rationalToLean"["rationalMultiplication"["rationalOfPair"[p], v]] == "Rat.mul"["rationalToLean"["rationalOfPair"[p]], "rationalToLean"[v]]],
            Function[{Typed[q, pairs]}, "equalityTransitivity"[
                "equalityCongruence"[Function[{Typed[i, "Int"]}, "RationalConversion.ofPair"[i, p[[2]] q[[2]] + p[[2]] + q[[2]]]], "integerToLeanMultiplication"[p[[1]], q[[1]]]],
                "RationalConversion.mul"["integerToLean"[p[[1]]], "integerToLean"[q[[1]]], p[[2]], q[[2]]]
            ]],
            y
        ]],
        x
    ]]
];
(* x is 0, and so is its inverse, or the inverse is the number whose product with x is 1 *)
prove["rationalToLeanInverse", ForAll[{Typed[x, Rationals]}, "rationalToLean"["rationalInverse"[x]] == "Rat.inv"["rationalToLean"[x]]],
    Function[{Typed[x, Rationals]}, InductiveRecursor[Decidable][
        Function[{Typed[w, Decidable[x == "rationalOfInteger"["integerOfNatural"[0]]]]}, "rationalToLean"["rationalInverse"[x]] == "Rat.inv"["rationalToLean"[x]]],
        Function[{Typed[h, Not[x == "rationalOfInteger"["integerOfNatural"[0]]]]}, "RationalConversion.inv_of_mul"["rationalToLean"[x], "rationalToLean"["rationalInverse"[x]],
            "equalityTransitivity"["equalitySymmetry"["rationalToLeanMultiplication"[x, "rationalInverse"[x]]],
                "equalityCongruence"[Function[{Typed[z, Rationals]}, "rationalToLean"[z]], "rationalMultiplicationInverse"[x, h]]]]],
        Function[{Typed[h, x == "rationalOfInteger"["integerOfNatural"[0]]]}, Construct["equalitySubstitution", Rationals,
            Function[{Typed[z, Rationals]}, "rationalToLean"["rationalInverse"[z]] == "Rat.inv"["rationalToLean"[z]]],
            "rationalOfInteger"["integerOfNatural"[0]], x, "equalitySymmetry"[h], "RationalConversion.inv_zero"]],
        "rationalEqualityDecidable"[x, "rationalOfInteger"["integerOfNatural"[0]]]
    ]]
];

(* === the order: y is x plus n / (d + 1) === *)
prove["rationalToLeanShift", ForAll[{Typed[x, Rationals], Typed[n, NonNegativeIntegers], Typed[d, NonNegativeIntegers]},
        "rationalToLean"["rationalAddition"[x, "rationalOfPair"["pair"["integerOfNatural"[n], d]]]] == "Rat.add"["rationalToLean"[x], "RationalConversion.ofPair"["Int.ofNat"[n], d]]],
    Function[{Typed[x, Rationals], Typed[n, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, "equalityTransitivity"[
        "rationalToLeanAddition"[x, "rationalOfPair"["pair"["integerOfNatural"[n], d]]],
        "equalityCongruence"[Function[{Typed[i, "Int"]}, "Rat.add"["rationalToLean"[x], "RationalConversion.ofPair"[i, d]]], "integerToLeanOfNatural"[n]]
    ]]
];
prove["rationalToLeanLessEqual", ForAll[{Typed[x, Rationals], Typed[y, Rationals]}, Implies["rationalLessEqual"[x, y], "RationalConversion.le"["rationalToLean"[x], "rationalToLean"[y]]]],
    Function[{Typed[x, Rationals], Typed[y, Rationals], Typed[h, "rationalLessEqual"[x, y]]}, InductiveRecursor[Exists][
        Function[{Typed[w, "rationalLessEqual"[x, y]]}, "RationalConversion.le"["rationalToLean"[x], "rationalToLean"[y]]],
        Function[{Typed[n, NonNegativeIntegers], Typed[k, Exists[{Typed[d, NonNegativeIntegers]}, y == "rationalAddition"[x, "rationalOfPair"["pair"["integerOfNatural"[n], d]]]]]}, InductiveRecursor[Exists][
            Function[{Typed[w, Exists[{Typed[d, NonNegativeIntegers]}, y == "rationalAddition"[x, "rationalOfPair"["pair"["integerOfNatural"[n], d]]]]]}, "RationalConversion.le"["rationalToLean"[x], "rationalToLean"[y]]],
            Function[{Typed[d, NonNegativeIntegers], Typed[e, y == "rationalAddition"[x, "rationalOfPair"["pair"["integerOfNatural"[n], d]]]]}, "RationalConversion.le_of_eq_add"["rationalToLean"[x], "rationalToLean"[y], n, d,
                "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, Rationals]}, "rationalToLean"[z]], e], "rationalToLeanShift"[x, n, d]]]],
            k
        ]],
        h
    ]]
];
prove["rationalFromLeanLessEqual", ForAll[{Typed[x, Rationals], Typed[y, Rationals]}, Implies["RationalConversion.le"["rationalToLean"[x], "rationalToLean"[y]], "rationalLessEqual"[x, y]]],
    Function[{Typed[x, Rationals], Typed[y, Rationals], Typed[h, "RationalConversion.le"["rationalToLean"[x], "rationalToLean"[y]]]}, InductiveRecursor[Exists][
        Function[{Typed[w, Exists[{Typed[n, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, "rationalToLean"[y] == "Rat.add"["rationalToLean"[x], "RationalConversion.ofPair"["Int.ofNat"[n], d]]]]}, "rationalLessEqual"[x, y]],
        Function[{Typed[n, NonNegativeIntegers], Typed[k, Exists[{Typed[d, NonNegativeIntegers]}, "rationalToLean"[y] == "Rat.add"["rationalToLean"[x], "RationalConversion.ofPair"["Int.ofNat"[n], d]]]]}, InductiveRecursor[Exists][
            Function[{Typed[w, Exists[{Typed[d, NonNegativeIntegers]}, "rationalToLean"[y] == "Rat.add"["rationalToLean"[x], "RationalConversion.ofPair"["Int.ofNat"[n], d]]]]}, "rationalLessEqual"[x, y]],
            Function[{Typed[d, NonNegativeIntegers], Typed[e, "rationalToLean"[y] == "Rat.add"["rationalToLean"[x], "RationalConversion.ofPair"["Int.ofNat"[n], d]]]}, "existsIntroduction"[n, "existsIntroduction"[d,
                "rationalToLeanInjective"[y, "rationalAddition"[x, "rationalOfPair"["pair"["integerOfNatural"[n], d]]], "equalityTransitivity"[e, "equalitySymmetry"["rationalToLeanShift"[x, n, d]]]]]]],
            k
        ]],
        "RationalConversion.eq_add_of_le"["rationalToLean"[x], "rationalToLean"[y], h]
    ]]
];
];
