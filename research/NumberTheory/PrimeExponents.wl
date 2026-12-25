(* the exponent of a prime in a number, and an order between numbers with known images. Needs PrimeFactors.wl in store *)
prove["lessEqualOfEqual", ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers], Typed[d, NonNegativeIntegers], Typed[e, a == c], Typed[g, b == d]}, Equivalent[a <= b, "Nat.le"[c, d]]],
    Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers], Typed[d, NonNegativeIntegers], Typed[e, a == c], Typed[g, b == d]}, Construct["equalitySubstitution", NonNegativeIntegers, Function[{Typed[z, NonNegativeIntegers]}, Equivalent[a <= b, "Nat.le"[z, d]]], a, c, e, Construct["equalitySubstitution", NonNegativeIntegers, Function[{Typed[z, NonNegativeIntegers]}, Equivalent[a <= b, "Nat.le"[a, z]]], b, d, g,
        "equivalentIntroduction"[
        Function[{Typed[h, a <= b]}, "lessEqualToLean"[a, b, h]],
        Function[{Typed[h, "Nat.le"[a, b]]}, "lessEqualFromLean"[a, b, h]]]]]]
];
prove["exponentAtPrime", ForAll[{Typed[n, NonNegativeIntegers], Typed[d, NonNegativeIntegers], Typed[h1, 1 <= n], Typed[hp, "Nat.Prime"[d]]}, IntegerExponent[n, If[d >= 2, d, 2]] == "TypeTheory.exponent"[d, n]],
    Function[{Typed[n, NonNegativeIntegers], Typed[d, NonNegativeIntegers], Typed[h1, 1 <= n], Typed[hp, "Nat.Prime"[d]]}, "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, IntegerExponent[n, z]], "naturalDecision"["lessEqualDecidable"[2, d], d, 2, d, Function[{Typed[h, d >= 2]}, "equalityReflexivity"[d]], Function[{Typed[h, Not[d >= 2]]}, InductiveRecursor[False][Function[{Typed[w, False]}, 2 == d], h["lessEqualFromLean"[2, d, "PureMath.prime_two"[d, hp]]]]]]], "TypeTheory.integerExponent_eq"[n, d, "lessEqualToLean"[1, n, h1], "PureMath.prime_two"[d, hp]]]]
];
