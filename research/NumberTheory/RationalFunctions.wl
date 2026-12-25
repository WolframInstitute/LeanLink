(* functions of TypeTheory's "NumberTheory" on the rationals are Mathlib's at the images of their arguments, for all
   rationals. Needs RationalConversion.wl and IntegerFunctions.wl in store. *)
With[{pairs = Unevaluated[CartesianProductType[Integers, NonNegativeIntegers]]},
proveChain["floorOfPairToLean", ForAll[{Typed[p, pairs]}, "integerToLean"["integerQuotient"[p[[1]], "integerOfNatural"[p[[2]] + 1]]] == "TypeTheory.floor"["RationalConversion.ofPair"["integerToLean"[p[[1]]], p[[2]]]]],
    {Typed[p, pairs]},
    "integerQuotientMathlib"[p[[1]], "integerOfNatural"[p[[2]] + 1]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.fdiv"["integerToLean"[p[[1]]], z]], "integerToLeanOfNatural"[p[[2]] + 1]],
    "TypeTheory.floor_ofPair"["integerToLean"[p[[1]]], p[[2]]]
];
prove["floorMathlib", ForAll[{Typed[x, Rationals]}, "integerToLean"[Floor[x]] == "TypeTheory.floor"["rationalToLean"[x]]],
    Function[{Typed[x, Rationals]}, Construct[QuotientInduction, pairs, "rationalRelation",
        Function[{Typed[u, Rationals]}, "integerToLean"[Floor[u]] == "TypeTheory.floor"["rationalToLean"[u]]],
        Function[{Typed[p, pairs]}, "floorOfPairToLean"[p]], x]]
];
proveChain["numeratorOfPairToLean",
    ForAll[{Typed[p, pairs]}, "integerToLean"["integerQuotient"[p[[1]], "integerOfNatural"[GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1]]]] == "Rat.num"["RationalConversion.ofPair"["integerToLean"[p[[1]]], p[[2]]]]],
    {Typed[p, pairs]},
    "integerQuotientMathlib"[p[[1]], "integerOfNatural"[GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1]]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.fdiv"["integerToLean"[p[[1]]], z]], "integerToLeanOfNatural"[GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1]]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Int.fdiv"["integerToLean"[p[[1]]], "Int.ofNat"[z]]], "gcdMathlib"["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Int.fdiv"["integerToLean"[p[[1]]], "Int.ofNat"["Nat.gcd"[z, p[[2]] + 1]]]], "absoluteMathlib"[p[[1]]]],
    "TypeTheory.numerator_ofPair"["integerToLean"[p[[1]]], p[[2]]]
];
prove["numeratorMathlib", ForAll[{Typed[x, Rationals]}, "integerToLean"[Numerator[x]] == "Rat.num"["rationalToLean"[x]]],
    Function[{Typed[x, Rationals]}, Construct[QuotientInduction, pairs, "rationalRelation",
        Function[{Typed[u, Rationals]}, "integerToLean"[Numerator[u]] == "Rat.num"["rationalToLean"[u]]],
        Function[{Typed[p, pairs]}, "numeratorOfPairToLean"[p]], x]]
];
proveChain["denominatorOfPairToLean",
    ForAll[{Typed[p, pairs]}, Quotient[p[[2]] + 1, GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1]] == "Rat.den"["RationalConversion.ofPair"["integerToLean"[p[[1]]], p[[2]]]]],
    {Typed[p, pairs]},
    "quotientMathlib"[p[[2]] + 1, GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Nat.div"[p[[2]] + 1, z]], "gcdMathlib"["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Nat.div"[p[[2]] + 1, "Nat.gcd"[z, p[[2]] + 1]]], "absoluteMathlib"[p[[1]]]],
    "TypeTheory.denominator_ofPair"["integerToLean"[p[[1]]], p[[2]]]
];
prove["denominatorMathlib", ForAll[{Typed[x, Rationals]}, Denominator[x] == "Rat.den"["rationalToLean"[x]]],
    Function[{Typed[x, Rationals]}, Construct[QuotientInduction, pairs, "rationalRelation",
        Function[{Typed[u, Rationals]}, Denominator[u] == "Rat.den"["rationalToLean"[u]]],
        Function[{Typed[p, pairs]}, "denominatorOfPairToLean"[p]], x]]
]
];
proveChain["ceilingMathlib", ForAll[{Typed[x, Rationals]}, "integerToLean"[Ceiling[x]] == "TypeTheory.ceiling"["rationalToLean"[x]]],
    {Typed[x, Rationals]},
    "integerToLeanNegation"[Floor["rationalNegation"[x]]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.neg"[z]], "floorMathlib"["rationalNegation"[x]]],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Int.neg"["TypeTheory.floor"[z]]], "rationalToLeanNegation"[x]],
    "TypeTheory.ceiling_eq"["rationalToLean"[x]]
];
