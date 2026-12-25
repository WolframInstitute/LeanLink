(* IntegerLength, BitLength, IntegerExponent, StirlingS1, LucasL and LiouvilleLambda on integers. Needs PrimeFactors.wl in
   store. IntegerLength and IntegerExponent are Mathlib's for a base of 2 or more, and the exponent for n >= 1 *)
native["NumberTheory/DigitSums.wl"];
prove["bitLengthMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, BitLength[n] == "Nat.size"[n]], "TypeTheory.bitLength_eq"];
prove["integerExponentMathlib",
    ForAll[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 1 <= n], Typed[g, 2 <= b]}, IntegerExponent[n, b] == "TypeTheory.exponent"[b, n]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 1 <= n], Typed[g, 2 <= b]},
        "TypeTheory.integerExponent_eq"[n, b, "lessEqualToLean"[1, n, h], "lessEqualToLean"[2, b, g]]]
];
prove["lucasMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, LucasL[n] == "TypeTheory.lucas"[n]], "TypeTheory.lucas_eq"];
proveChain["stirlingS1Mathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, "integerToLean"[StirlingS1[n, k]] == "TypeTheory.stirlingS1"[n, k]],
    {Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]},
    "integerToLeanMultiplication"["integerPower"["integerNegation"["integerOfNatural"[1]], n + k], "integerOfNatural"["stirlingCycles"[n, k]]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"[z, "integerToLean"["integerOfNatural"["stirlingCycles"[n, k]]]]], "signPowerToLean"[n + k]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"["Int.pow"["Int.neg"["Int.ofNat"[1]], n + k], z]], "integerToLeanOfNatural"["stirlingCycles"[n, k]]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Int.mul"["Int.pow"["Int.neg"["Int.ofNat"[1]], n + k], "Int.ofNat"[z]]], "TypeTheory.stirlingCycles_eq"[n, k]],
    "TypeTheory.stirlingS1_eq"[n, k]
];
proveChain["integerLiouvilleMathlib",
    ForAll[{Typed[x, Integers], Typed[h, 1 <= "integerAbsoluteNatural"[x]]}, "integerToLean"[LiouvilleLambda[x]] == "TypeTheory.lambda"["Int.natAbs"["integerToLean"[x]]]],
    {Typed[x, Integers], Typed[h, 1 <= "integerAbsoluteNatural"[x]]},
    "liouvilleMathlib"["integerAbsoluteNatural"[x], h],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.lambda"[z]], "absoluteMathlib"[x]]
];
prove["absNaturalMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, Abs[n] == n], Function[{Typed[n, NonNegativeIntegers]}, "equalityReflexivity"[n]]];
