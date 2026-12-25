(* JacobiSymbol and KroneckerSymbol at every pair of integers. Needs EulerNumbers.wl in store. *)
proveChain["kroneckerMathlib",
    ForAll[{Typed[a, Integers], Typed[n, Integers]}, "integerToLean"[KroneckerSymbol[a, n]] == "TypeTheory.kronecker"["integerToLean"[a], "integerToLean"[n]]],
    {Typed[a, Integers], Typed[n, Integers]},
    "timesToLean"["signToLean"["and"["not"["equal"["integerNormalPair"[n][[2]], 0]], "not"["equal"["integerNormalPair"[a][[2]], 0]]]],
        "kroneckerOfNaturalToLean"[a, "integerNormalPair"[n][[1]] + "integerNormalPair"[n][[2]]]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "jacobiOfParts"[a, z, "integerNormalPair"[n][[2]], "integerNormalPair"[a][[2]]]], "normalPairFirst"[n]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "jacobiOfParts"[a, "Int.toNat"["integerToLean"[n]], z, "integerNormalPair"[a][[2]]]], "normalPairSecond"[n]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "jacobiOfParts"[a, "Int.toNat"["integerToLean"[n]], "Int.toNat"["Int.neg"["integerToLean"[n]]], z]], "normalPairSecond"[a]],
    "TypeTheory.kronecker_eq"["integerToLean"[a], "integerToLean"[n], "residueNatural"[a, 8], "integerNormalPair"[a][[1]] + "integerNormalPair"[a][[2]],
        Function[{Typed[m, NonNegativeIntegers]}, "residueNatural"[a, m]], "residueToLean"[a, 8], "absoluteMathlib"[a], "residueToLean"[a]]
];
prove["jacobiMathlib", ForAll[{Typed[a, Integers], Typed[n, Integers]}, "integerToLean"[JacobiSymbol[a, n]] == "TypeTheory.kronecker"["integerToLean"[a], "integerToLean"[n]]], "kroneckerMathlib"];
