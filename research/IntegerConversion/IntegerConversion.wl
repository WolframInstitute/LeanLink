(* The conversion between TypeTheory's Integers and Lean's Int, added to store by BridgeChecks.wl's define and prove; the
   store has the facts of IntegerConversion.lean *)
With[{pairs = Unevaluated[CartesianProductType[NonNegativeIntegers, NonNegativeIntegers]]},
define["integerToLean", Typed[
    Function[{Typed[x, Integers]}, QuotientLift[
        Function[{Typed[p, pairs]}, "IntegerConversion.ofPair"[p[[1]], p[[2]]]],
        Function[{Typed[p, pairs], Typed[q, pairs], Typed[e, "integerRelation"[p, q]]}, "IntegerConversion.respects"[p[[1]], p[[2]], q[[1]], q[[2]], e]],
        x
    ]],
    TypeSpecifier[{Integers} -> "Int"]
]];
define["integerFromLean", Typed[
    Function[{Typed[z, "Int"]}, InductiveRecursor["Int"][
        Function[{Typed[t, "Int"]}, Integers],
        Function[{Typed[n, NonNegativeIntegers]}, "integerOfNatural"[n]],
        Function[{Typed[n, NonNegativeIntegers]}, "integerNegation"["integerOfNatural"[n + 1]]],
        z
    ]],
    TypeSpecifier[{"Int"} -> Integers]
]];
prove["integerToLeanFromLean", ForAll[{Typed[z, "Int"]}, "integerToLean"["integerFromLean"[z]] == z],
    Function[{Typed[z, "Int"]}, InductiveRecursor["Int"][
        Function[{Typed[t, "Int"]}, "integerToLean"["integerFromLean"[t]] == t],
        Function[{Typed[n, NonNegativeIntegers]}, "IntegerConversion.ofNat"[n]],
        Function[{Typed[n, NonNegativeIntegers]}, "IntegerConversion.negSucc"[n]],
        z
    ]]
];
prove["integerToLeanInjective", ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies["integerToLean"[x] == "integerToLean"[y], x == y]],
    Function[{Typed[x, Integers], Typed[y, Integers]}, Construct[QuotientInduction, pairs, "integerRelation",
        Function[{Typed[u, Integers]}, Implies["integerToLean"[u] == "integerToLean"[y], u == y]],
        Function[{Typed[p, pairs]}, Construct[QuotientInduction, pairs, "integerRelation",
            Function[{Typed[v, Integers]}, Implies["integerToLean"["integerOfPair"[p]] == "integerToLean"[v], "integerOfPair"[p] == v]],
            Function[{Typed[q, pairs], Typed[h, "integerToLean"["integerOfPair"[p]] == "integerToLean"["integerOfPair"[q]]]},
                "quotientSoundness"[Typed["IntegerConversion.injective"[p[[1]], p[[2]], q[[1]], q[[2]], h], "integerRelation"[p, q]]]],
            y
        ]],
        x
    ]]
];
prove["integerFromLeanToLean", ForAll[{Typed[x, Integers]}, "integerFromLean"["integerToLean"[x]] == x],
    Function[{Typed[x, Integers]}, "integerToLeanInjective"["integerFromLean"["integerToLean"[x]], x, "integerToLeanFromLean"["integerToLean"[x]]]]
];

(* === the structure === *)
prove["integerToLeanOfNatural", ForAll[{Typed[n, NonNegativeIntegers]}, "integerToLean"["integerOfNatural"[n]] == "Int.ofNat"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, "IntegerConversion.ofNat"[n]]];
prove["integerToLeanZero", "integerToLean"["integerOfNatural"[0]] == "Int.ofNat"[0], "integerToLeanOfNatural"[0]];
prove["integerToLeanOne", "integerToLean"["integerOfNatural"[1]] == "Int.ofNat"[1], "integerToLeanOfNatural"[1]];
prove["integerToLeanNegation", ForAll[{Typed[x, Integers]}, "integerToLean"["integerNegation"[x]] == "Int.neg"["integerToLean"[x]]],
    Function[{Typed[x, Integers]}, Construct[QuotientInduction, pairs, "integerRelation",
        Function[{Typed[u, Integers]}, "integerToLean"["integerNegation"[u]] == "Int.neg"["integerToLean"[u]]],
        Function[{Typed[p, pairs]}, "IntegerConversion.neg"[p[[1]], p[[2]]]],
        x
    ]]
];
Scan[
    Function[row, With[{name = row[[1]], own = row[[2]], lean = row[[3]], fact = row[[4]]},
        prove[name, ForAll[{Typed[x, Integers], Typed[y, Integers]}, "integerToLean"[own[x, y]] == lean["integerToLean"[x], "integerToLean"[y]]],
            Function[{Typed[x, Integers], Typed[y, Integers]}, Construct[QuotientInduction, pairs, "integerRelation",
                Function[{Typed[u, Integers]}, "integerToLean"[own[u, y]] == lean["integerToLean"[u], "integerToLean"[y]]],
                Function[{Typed[p, pairs]}, Construct[QuotientInduction, pairs, "integerRelation",
                    Function[{Typed[v, Integers]}, "integerToLean"[own["integerOfPair"[p], v]] == lean["integerToLean"["integerOfPair"[p]], "integerToLean"[v]]],
                    Function[{Typed[q, pairs]}, fact[p[[1]], p[[2]], q[[1]], q[[2]]]],
                    y
                ]],
                x
            ]]]
    ]],
    {
        {"integerToLeanAddition", "integerAddition", "Int.add", "IntegerConversion.add"},
        {"integerToLeanMultiplication", "integerMultiplication", "Int.mul", "IntegerConversion.mul"}
    }
];
prove["integerToLeanSubtraction", ForAll[{Typed[x, Integers], Typed[y, Integers]}, "integerToLean"["integerSubtraction"[x, y]] == "Int.sub"["integerToLean"[x], "integerToLean"[y]]],
    Function[{Typed[x, Integers], Typed[y, Integers]}, "equalityTransitivity"[
        "integerToLeanAddition"[x, "integerNegation"[y]],
        "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"["integerToLean"[x], z]], "integerToLeanNegation"[y]]
    ]]
];
prove["integerToLeanShift", ForAll[{Typed[x, Integers], Typed[n, NonNegativeIntegers]}, "integerToLean"["integerAddition"[x, "integerOfNatural"[n]]] == "Int.add"["integerToLean"[x], "Int.ofNat"[n]]],
    Function[{Typed[x, Integers], Typed[n, NonNegativeIntegers]}, "equalityTransitivity"[
        "integerToLeanAddition"[x, "integerOfNatural"[n]],
        "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"["integerToLean"[x], z]], "integerToLeanOfNatural"[n]]
    ]]
];
prove["integerToLeanLessEqual", ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies["integerLessEqual"[x, y], "Int.le"["integerToLean"[x], "integerToLean"[y]]]],
    Function[{Typed[x, Integers], Typed[y, Integers], Typed[h, "integerLessEqual"[x, y]]}, InductiveRecursor[Exists][
        Function[{Typed[w, "integerLessEqual"[x, y]]}, "Int.le"["integerToLean"[x], "integerToLean"[y]]],
        Function[{Typed[n, NonNegativeIntegers], Typed[e, y == "integerAddition"[x, "integerOfNatural"[n]]]}, "IntegerConversion.le_of_eq_add"["integerToLean"[x], "integerToLean"[y], n,
            "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, Integers]}, "integerToLean"[z]], e], "integerToLeanShift"[x, n]]]],
        h
    ]]
];
prove["integerFromLeanLessEqual", ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies["Int.le"["integerToLean"[x], "integerToLean"[y]], "integerLessEqual"[x, y]]],
    Function[{Typed[x, Integers], Typed[y, Integers], Typed[h, "Int.le"["integerToLean"[x], "integerToLean"[y]]]}, InductiveRecursor[Exists][
        Function[{Typed[w, Exists[{Typed[n, NonNegativeIntegers]}, "integerToLean"[y] == "Int.add"["integerToLean"[x], "Int.ofNat"[n]]]]}, "integerLessEqual"[x, y]],
        Function[{Typed[n, NonNegativeIntegers], Typed[e, "integerToLean"[y] == "Int.add"["integerToLean"[x], "Int.ofNat"[n]]]}, "existsIntroduction"[n,
            "integerToLeanInjective"[y, "integerAddition"[x, "integerOfNatural"[n]], "equalityTransitivity"[e, "equalitySymmetry"["integerToLeanShift"[x, n]]]]]],
        "IntegerConversion.eq_add_of_le"["integerToLean"[x], "integerToLean"[y], h]
    ]]
];
];
