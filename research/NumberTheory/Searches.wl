(* TypeTheory's searches are Mathlib's functions: NextPrime and Prime by Nat.nth, ModularInverse and MultiplicativeOrder
   in ZMod. Needs PrimeFactors.wl and IntegerExtensions.wl in store. *)
prove["nextPrimeMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, NextPrime[n] == "Nat.nth"["Nat.Prime", "Nat.primeCounting"[n]]], "TypeTheory.nextPrime_eq"["primeTest", "primeTestRight"]];
(* Prime[0] is 1 in TypeTheory, no prime; Mathlib numbers the primes from 0 *)
prove["nthPrimeMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[h, 1 <= n]}, Prime[n] == "Nat.nth"["Nat.Prime", Subtract[n, 1]]],
    Function[{Typed[n, NonNegativeIntegers], Typed[h, 1 <= n]}, "TypeTheory.prime_eq"["primeTest", "primeTestRight", n, "lessEqualToLean"[1, n, h]]]
];
prove["nextPrimeByCountMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers], Typed[h, 1 <= k]}, NextPrime[n, k] == "Nat.nth"["Nat.Prime", Subtract["Nat.primeCounting"[n] + k, 1]]],
    Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers], Typed[h, 1 <= k]}, "TypeTheory.nextPrimes_eq"["primeTest", "primeTestRight", n, k, "lessEqualToLean"[1, k, h]]]
];

(* 0 <= x, on both sides *)
prove["zeroLessEqualToLean", ForAll[{Typed[x, Integers]}, Equivalent["integerLessEqual"["integerOfNatural"[0], x], "Int.le"["Int.ofNat"[0], "integerToLean"[x]]]],
    Function[{Typed[x, Integers]}, "equivalentIntroduction"[
        Function[{Typed[h, "integerLessEqual"["integerOfNatural"[0], x]]}, Construct["equalitySubstitution", "Int", Function[{Typed[z, "Int"]}, "Int.le"[z, "integerToLean"[x]]],
            "integerToLean"["integerOfNatural"[0]], "Int.ofNat"[0], "integerToLeanOfNatural"[0], "integerToLeanLessEqual"["integerOfNatural"[0], x, h]]],
        Function[{Typed[h, "Int.le"["Int.ofNat"[0], "integerToLean"[x]]]}, "integerFromLeanLessEqual"["integerOfNatural"[0], x, Construct["equalitySubstitution", "Int", Function[{Typed[z, "Int"]}, "Int.le"[z, "integerToLean"[x]]],
            "Int.ofNat"[0], "integerToLean"["integerOfNatural"[0]], "equalitySymmetry"["integerToLeanOfNatural"[0]], h]]]
    ]]
];
(* a property of the value of an If, by the two cases *)
prove["decisionProperty",
    ForAll[{TypedImplicit[p, TypeUniverse[0]], Typed[d, Decidable[p]], Typed[a, Integers], Typed[b, Integers], Typed[q, TypeSpecifier[{Integers} -> TypeUniverse[0]]]},
        Implies[Implies[p, q[a]], Implies[Implies[Not[p], q[b]], q[Construct[If, Integers, p, d, a, b]]]]],
    Function[{TypedImplicit[p, TypeUniverse[0]], Typed[d, Decidable[p]], Typed[a, Integers], Typed[b, Integers], Typed[q, TypeSpecifier[{Integers} -> TypeUniverse[0]]], Typed[f, Implies[p, q[a]]], Typed[g, Implies[Not[p], q[b]]]},
        InductiveRecursor[Decidable][Function[{Typed[e, Decidable[p]]}, q[Construct[If, Integers, p, e, a, b]]],
            Function[{Typed[h, Not[p]]}, g[h]], Function[{Typed[h, p]}, f[h]], d]]
];
(* the first prime above x among the integers, where -2, -3 and so on are primes *)
With[{next = Unevaluated[Function[{Typed[y, Integers]}, "TypeTheory.isNextPrime"["integerToLean"[x], "integerToLean"[y]]]], n = Unevaluated["integerAbsoluteNatural"[x]]},
prove["integerNextPrimeMathlib", ForAll[{Typed[x, Integers]}, "TypeTheory.isNextPrime"["integerToLean"[x], "integerToLean"[NextPrime[x]]]],
    Function[{Typed[x, Integers]}, "decisionProperty"["integerLessEqualDecidable"["integerOfNatural"[0], x], "integerOfNatural"[NextPrime["integerAbsoluteNatural"[x]]],
        If["integerAbsoluteNatural"[x] <= 2, "integerOfNatural"[2], "integerNegation"["integerOfNatural"["previousPrime"["integerAbsoluteNatural"[x]]]]], next,
        Function[{Typed[h, "integerLessEqual"["integerOfNatural"[0], x]]}, Construct["equalitySubstitution", "Int", Function[{Typed[z, "Int"]}, "TypeTheory.isNextPrime"["integerToLean"[x], z]],
            "Int.ofNat"["TypeTheory.nextPrime"["integerAbsoluteNatural"[x]]], "integerToLean"["integerOfNatural"[NextPrime["integerAbsoluteNatural"[x]]]],
            "equalitySymmetry"["positiveValueToLean"[NextPrime["integerAbsoluteNatural"[x]], "TypeTheory.nextPrime"["integerAbsoluteNatural"[x]], "nextPrimeMathlib"[n]]],
            "TypeTheory.next_nonnegative"["integerToLean"[x], n, "absoluteMathlib"[x], "forward"["zeroLessEqualToLean"[x], h]]]],
        Function[{Typed[h, Not["integerLessEqual"["integerOfNatural"[0], x]]]}, "decisionProperty"["lessEqualDecidable"["integerAbsoluteNatural"[x], 2], "integerOfNatural"[2],
            "integerNegation"["integerOfNatural"["previousPrime"["integerAbsoluteNatural"[x]]]], next,
            Function[{Typed[g, "integerAbsoluteNatural"[x] <= 2]}, Construct["equalitySubstitution", "Int", Function[{Typed[z, "Int"]}, "TypeTheory.isNextPrime"["integerToLean"[x], z]],
                "Int.ofNat"[2], "integerToLean"["integerOfNatural"[2]], "equalitySymmetry"["integerToLeanOfNatural"[2]],
                "TypeTheory.next_near"["integerToLean"[x], n, "absoluteMathlib"[x], "contraposition"["zeroLessEqualToLean"[x], h], "lessEqualToLean"["integerAbsoluteNatural"[x], 2, g]]]],
            Function[{Typed[g, Not["integerAbsoluteNatural"[x] <= 2]]}, Construct["equalitySubstitution", "Int", Function[{Typed[z, "Int"]}, "TypeTheory.isNextPrime"["integerToLean"[x], z]],
                "Int.neg"["Int.ofNat"["previousPrime"["integerAbsoluteNatural"[x]]]], "integerToLean"["integerNegation"["integerOfNatural"["previousPrime"["integerAbsoluteNatural"[x]]]]],
                "equalitySymmetry"["negativeToLean"["previousPrime"["integerAbsoluteNatural"[x]]]],
                "TypeTheory.next_negative"["primeTest", "primeTestRight", "integerToLean"[x], n, "absoluteMathlib"[x], "contraposition"["zeroLessEqualToLean"[x], h],
                    Function[{Typed[l, "Nat.le"["integerAbsoluteNatural"[x], 2]]}, g["lessEqualFromLean"["integerAbsoluteNatural"[x], 2, l]]]]]]]]]]
]
];

(* === modulo m === *)
prove["equationToLean", ForAll[{Typed[x, Integers], Typed[y, Integers], Typed[u, "Int"], Typed[v, "Int"], Typed[f, "integerToLean"[x] == u], Typed[g, "integerToLean"[y] == v]}, Equivalent[x == y, u == v]],
    Function[{Typed[x, Integers], Typed[y, Integers], Typed[u, "Int"], Typed[v, "Int"], Typed[f, "integerToLean"[x] == u], Typed[g, "integerToLean"[y] == v]}, "equivalentIntroduction"[
        Function[{Typed[h, x == y]}, "equalityTransitivity"["equalitySymmetry"[f], "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, Integers]}, "integerToLean"[z]], h], g]]],
        Function[{Typed[h, u == v]}, "integerToLeanInjective"[x, y, "equalityTransitivity"[f, "equalityTransitivity"[h, "equalitySymmetry"[g]]]]]
    ]]
];
proveChain["residueOfToLean", ForAll[{Typed[x, Integers], Typed[u, "Int"], Typed[m, NonNegativeIntegers], Typed[h, "integerToLean"[x] == u]}, "integerToLean"["integerMod"[x, "integerOfNatural"[m]]] == "Int.fmod"[u, "Int.ofNat"[m]]],
    {Typed[x, Integers], Typed[u, "Int"], Typed[m, NonNegativeIntegers], Typed[h, "integerToLean"[x] == u]},
    "integerModMathlib"[x, "integerOfNatural"[m]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.fmod"["integerToLean"[x], z]], "integerToLeanOfNatural"[m]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.fmod"[z, "Int.ofNat"[m]]], h]
];
define["inverseTest", Typed[Function[{Typed[a, Integers], Typed[m, NonNegativeIntegers], Typed[k, NonNegativeIntegers]},
    DecideProposition["integerMod"["integerMultiplication"[a, "integerOfNatural"[k]], "integerOfNatural"[m]] == "integerMod"["integerOfNatural"[1], "integerOfNatural"[m]]]], TypeSpecifier[{Integers, NonNegativeIntegers, NonNegativeIntegers} -> Booleans]]];
define["orderTest", Typed[Function[{Typed[a, Integers], Typed[m, NonNegativeIntegers], Typed[k, NonNegativeIntegers]},
    DecideProposition[PowerMod[a, k, "integerOfNatural"[m]] == "integerMod"["integerOfNatural"[1], "integerOfNatural"[m]]]], TypeSpecifier[{Integers, NonNegativeIntegers, NonNegativeIntegers} -> Booleans]]];
prove["inverseTestRight", ForAll[{Typed[a, Integers], Typed[m, NonNegativeIntegers], Typed[k, NonNegativeIntegers]},
        Equivalent["inverseTest"[a, m, k] == "true", "Int.fmod"["Int.mul"["integerToLean"[a], "Int.ofNat"[k]], "Int.ofNat"[m]] == "Int.fmod"["Int.ofNat"[1], "Int.ofNat"[m]]]],
    Function[{Typed[a, Integers], Typed[m, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, "equivalentTransitivity"[
        "decisionTrue"["integerEqualityDecidable"["integerMod"["integerMultiplication"[a, "integerOfNatural"[k]], "integerOfNatural"[m]], "integerMod"["integerOfNatural"[1], "integerOfNatural"[m]]]],
        "equationToLean"["integerMod"["integerMultiplication"[a, "integerOfNatural"[k]], "integerOfNatural"[m]], "integerMod"["integerOfNatural"[1], "integerOfNatural"[m]],
            "Int.fmod"["Int.mul"["integerToLean"[a], "Int.ofNat"[k]], "Int.ofNat"[m]], "Int.fmod"["Int.ofNat"[1], "Int.ofNat"[m]],
            "residueOfToLean"["integerMultiplication"[a, "integerOfNatural"[k]], "Int.mul"["integerToLean"[a], "Int.ofNat"[k]], m, "equalityTransitivity"["integerToLeanMultiplication"[a, "integerOfNatural"[k]],
                "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"["integerToLean"[a], z]], "integerToLeanOfNatural"[k]]]],
            "residueOfToLean"["integerOfNatural"[1], "Int.ofNat"[1], m, "integerToLeanOfNatural"[1]]]]]
];
prove["orderTestRight", ForAll[{Typed[a, Integers], Typed[m, NonNegativeIntegers], Typed[k, NonNegativeIntegers]},
        Equivalent["orderTest"[a, m, k] == "true", "Int.fmod"["Int.pow"["integerToLean"[a], k], "Int.ofNat"[m]] == "Int.fmod"["Int.ofNat"[1], "Int.ofNat"[m]]]],
    Function[{Typed[a, Integers], Typed[m, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, "equivalentTransitivity"[
        "decisionTrue"["integerEqualityDecidable"[PowerMod[a, k, "integerOfNatural"[m]], "integerMod"["integerOfNatural"[1], "integerOfNatural"[m]]]],
        "equationToLean"[PowerMod[a, k, "integerOfNatural"[m]], "integerMod"["integerOfNatural"[1], "integerOfNatural"[m]],
            "Int.fmod"["Int.pow"["integerToLean"[a], k], "Int.ofNat"[m]], "Int.fmod"["Int.ofNat"[1], "Int.ofNat"[m]],
            "equalityTransitivity"["integerPowerModMathlib"[a, k, "integerOfNatural"[m]],
                "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.fmod"["Int.pow"["integerToLean"[a], k], z]], "integerToLeanOfNatural"[m]]],
            "residueOfToLean"["integerOfNatural"[1], "Int.ofNat"[1], m, "integerToLeanOfNatural"[1]]]]]
];
(* TypeTheory gives 0 where a has no inverse; Mathlib's inverse in ZMod m of such an a is another number *)
prove["modularInverseMathlib", ForAll[{Typed[a, Integers], Typed[m, NonNegativeIntegers], Typed[h, 1 <= m], Typed[g, GCD[a, "integerOfNatural"[m]] == 1]},
        ModularInverse[a, m] == "TypeTheory.inverse"["integerToLean"[a], m]],
    Function[{Typed[a, Integers], Typed[m, NonNegativeIntegers], Typed[h, 1 <= m], Typed[g, GCD[a, "integerOfNatural"[m]] == 1]},
        "TypeTheory.inverse_eq"["integerToLean"[a], m, "lessEqualToLean"[1, m, h],
            "equalityTransitivity"["equalitySymmetry"["equalityTransitivity"["integerGCDMathlib"[a, "integerOfNatural"[m]],
                "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.gcd"["integerToLean"[a], z]], "integerToLeanOfNatural"[m]]]], g],
            "inverseTest"[a, m], "inverseTestRight"[a, m]]]
];
(* both are 0 where no power of a is 1 *)
prove["multiplicativeOrderMathlib", ForAll[{Typed[a, Integers], Typed[m, NonNegativeIntegers], Typed[h, 1 <= m]}, MultiplicativeOrder[a, m] == "TypeTheory.order"["integerToLean"[a], m]],
    Function[{Typed[a, Integers], Typed[m, NonNegativeIntegers], Typed[h, 1 <= m]},
        "TypeTheory.order_eq"["integerToLean"[a], m, "lessEqualToLean"[1, m, h], "orderTest"[a, m], "orderTestRight"[a, m]]]
];
