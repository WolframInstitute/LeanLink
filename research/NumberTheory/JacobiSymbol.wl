(* TypeTheory's JacobiSymbol is Mathlib's Jacobi symbol at every odd modulus, and its Legendre symbol at the odd primes and
   their negatives. Needs IntegerFunctions.wl in store. *)
prove["ifToLean",
    ForAll[{Typed[b, Booleans], TypedImplicit[x, Integers], TypedImplicit[y, Integers], TypedImplicit[u, "Int"], TypedImplicit[v, "Int"]},
        Implies["integerToLean"[x] == u, Implies["integerToLean"[y] == v,
            "integerToLean"[InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, Integers], x, y, b]] == InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, "Int"], u, v, b]]]],
    Function[{Typed[b, Booleans], TypedImplicit[x, Integers], TypedImplicit[y, Integers], TypedImplicit[u, "Int"], TypedImplicit[v, "Int"], Typed[h, "integerToLean"[x] == u], Typed[g, "integerToLean"[y] == v]},
        InductiveRecursor[Booleans][
            Function[{Typed[d, Booleans]}, "integerToLean"[InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, Integers], x, y, d]] == InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, "Int"], u, v, d]],
            h, g, b]]
];
prove["timesToLean",
    ForAll[{TypedImplicit[x, Integers], TypedImplicit[y, Integers], TypedImplicit[u, "Int"], TypedImplicit[v, "Int"]},
        Implies["integerToLean"[x] == u, Implies["integerToLean"[y] == v, "integerToLean"["integerMultiplication"[x, y]] == "Int.mul"[u, v]]]],
    Function[{TypedImplicit[x, Integers], TypedImplicit[y, Integers], TypedImplicit[u, "Int"], TypedImplicit[v, "Int"], Typed[h, "integerToLean"[x] == u], Typed[g, "integerToLean"[y] == v]},
        "equalityTransitivity"["integerToLeanMultiplication"[x, y], "equalityTransitivity"[
            "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"[z, "integerToLean"[y]]], h],
            "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"[u, z]], g]]]]
];
prove["signToLean", ForAll[{Typed[b, Booleans]}, "integerToLean"["jacobiSign"[b]] == "TypeTheory.jacobiSign"[b]],
    Function[{Typed[b, Booleans]}, "ifToLean"[b, "integerToLeanOfNatural"[1], "negativeToLean"[1]]]
];
prove["jacobiWithinToLean",
    ForAll[{Typed[t, NonNegativeIntegers], Typed[r, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, "integerToLean"["jacobiWithin"[t, r, m]] == "TypeTheory.jacobiWithin"[t, r, m]],
    Function[{Typed[t, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[j, NonNegativeIntegers]}, ForAll[{Typed[r, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, "integerToLean"["jacobiWithin"[j, r, m]] == "TypeTheory.jacobiWithin"[j, r, m]]],
        Function[{Typed[r, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, "integerToLeanOfNatural"[0]],
        Function[{Typed[j, NonNegativeIntegers], Typed[ih, ForAll[{Typed[r, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, "integerToLean"["jacobiWithin"[j, r, m]] == "TypeTheory.jacobiWithin"[j, r, m]]],
            Typed[r, NonNegativeIntegers], Typed[m, NonNegativeIntegers]},
            "ifToLean"["equal"[r, 0],
                "ifToLean"["equal"[Mod[r, 2], 0],
                    "timesToLean"["signToLean"["equal"[Mod[r, 4] + Mod[m, 4], 6]], ih[Mod[m, r], r]],
                    "timesToLean"["signToLean"["or"["equal"[Mod[m, 8], 3], "equal"[Mod[m, 8], 5]]], ih[Quotient[r, 2], m]]],
                "ifToLean"["equal"[m, 1], "integerToLeanOfNatural"[0], "integerToLeanOfNatural"[1]]]],
        t
    ]]
];
prove["kroneckerOfTwoToLean", ForAll[{Typed[r, NonNegativeIntegers], Typed[e, NonNegativeIntegers]}, "integerToLean"["kroneckerOfTwo"[r, e]] == "TypeTheory.kroneckerOfTwo"[r, e]],
    Function[{Typed[r, NonNegativeIntegers], Typed[e, NonNegativeIntegers]}, "ifToLean"["equal"[e, 0],
        "ifToLean"["equal"[Mod[r, 2], 0], "signToLean"["and"["equal"[Mod[e, 2], 1], "or"["equal"[r, 3], "equal"[r, 5]]]], "integerToLeanOfNatural"[0]],
        "integerToLeanOfNatural"[1]]]
];
define["residueNatural", Typed[
    Function[{Typed[a, Integers], Typed[m, NonNegativeIntegers]}, "integerNormalPair"[Mod[a, "integerOfNatural"[m]]][[1]]],
    TypeSpecifier[{Integers, NonNegativeIntegers} -> NonNegativeIntegers]
]];
proveChain["residueToLean", ForAll[{Typed[a, Integers], Typed[m, NonNegativeIntegers]}, "residueNatural"[a, m] == "Int.toNat"["Int.fmod"["integerToLean"[a], "Int.ofNat"[m]]]],
    {Typed[a, Integers], Typed[m, NonNegativeIntegers]},
    "normalPairFirst"[Mod[a, "integerOfNatural"[m]]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.toNat"[z]], "integerModMathlib"[a, "integerOfNatural"[m]]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.toNat"["Int.fmod"["integerToLean"[a], z]]], "integerToLeanOfNatural"[m]]
];
prove["kroneckerOfNaturalToLean",
    ForAll[{Typed[a, Integers], Typed[n, NonNegativeIntegers]}, "integerToLean"["kroneckerOfNatural"[a, n]] ==
        "TypeTheory.kroneckerOfNatural"["residueNatural"[a, 8], "integerNormalPair"[a][[1]] + "integerNormalPair"[a][[2]], Function[{Typed[m, NonNegativeIntegers]}, "residueNatural"[a, m]], n]],
    Function[{Typed[a, Integers], Typed[n, NonNegativeIntegers]}, "ifToLean"["equal"[n, 0],
        "timesToLean"["kroneckerOfTwoToLean"["residueNatural"[a, 8], IntegerExponent[n, 2]],
            "jacobiWithinToLean"[2 Quotient[n, 2^IntegerExponent[n, 2]], "residueNatural"[a, Quotient[n, 2^IntegerExponent[n, 2]]], Quotient[n, 2^IntegerExponent[n, 2]]]],
        "ifToLean"["equal"["integerNormalPair"[a][[1]] + "integerNormalPair"[a][[2]], 1], "integerToLeanOfNatural"[0], "integerToLeanOfNatural"[1]]]]
];
(* the symbol as a function of the parts of the modulus and of the numerator's negative part *)
define["jacobiOfParts", Typed[
    Function[{Typed[a, Integers], Typed[p, NonNegativeIntegers], Typed[q, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "Int.mul"[
        "TypeTheory.jacobiSign"["and"["not"["equal"[q, 0]], "not"["equal"[b, 0]]]],
        "TypeTheory.kroneckerOfNatural"["residueNatural"[a, 8], "integerNormalPair"[a][[1]] + "integerNormalPair"[a][[2]], Function[{Typed[m, NonNegativeIntegers]}, "residueNatural"[a, m]], p + q]
    ]],
    TypeSpecifier[{Integers, NonNegativeIntegers, NonNegativeIntegers, NonNegativeIntegers} -> "Int"]
]];
proveChain["jacobiSymbolMathlib",
    ForAll[{Typed[a, Integers], Typed[n, Integers], Typed[h, OddQ[n]]}, "integerToLean"[JacobiSymbol[a, n]] == "TypeTheory.signedJacobi"["integerToLean"[a], "integerToLean"[n]]],
    {Typed[a, Integers], Typed[n, Integers], Typed[h, OddQ[n]]},
    "timesToLean"["signToLean"["and"["not"["equal"["integerNormalPair"[n][[2]], 0]], "not"["equal"["integerNormalPair"[a][[2]], 0]]]],
        "kroneckerOfNaturalToLean"[a, "integerNormalPair"[n][[1]] + "integerNormalPair"[n][[2]]]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "jacobiOfParts"[a, z, "integerNormalPair"[n][[2]], "integerNormalPair"[a][[2]]]], "normalPairFirst"[n]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "jacobiOfParts"[a, "Int.toNat"["integerToLean"[n]], z, "integerNormalPair"[a][[2]]]], "normalPairSecond"[n]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "jacobiOfParts"[a, "Int.toNat"["integerToLean"[n]], "Int.toNat"["Int.neg"["integerToLean"[n]]], z]], "normalPairSecond"[a]],
    "TypeTheory.jacobi_eq"["integerToLean"[a], "integerToLean"[n], "residueNatural"[a, 8], "integerNormalPair"[a][[1]] + "integerNormalPair"[a][[2]],
        Function[{Typed[m, NonNegativeIntegers]}, "residueNatural"[a, m]], "residueToLean"[a],
        InductiveRecursor[Equivalent][Function[{Typed[w, Equivalent[OddQ[n], "TypeTheory.Odd"["integerToLean"[n]]]]}, "TypeTheory.Odd"["integerToLean"[n]]],
            Function[{Typed[f, Implies[OddQ[n], "TypeTheory.Odd"["integerToLean"[n]]]], Typed[g, Implies["TypeTheory.Odd"["integerToLean"[n]], OddQ[n]]]}, f[h]], "oddMathlib"[n]]]
];
