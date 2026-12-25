(* TypeTheory's counts of primes and prime factors are Mathlib's, for all arguments. Needs IntegerFunctions.wl in store. *)
(* the Boolean a decision computes is true exactly where its proposition holds *)
prove["decisionTrue", ForAll[{TypedImplicit[p, TypeUniverse[0]], Typed[d, Decidable[p]]}, Equivalent[Construct[DecideProposition, p, d] == "true", p]],
    Function[{TypedImplicit[p, TypeUniverse[0]], Typed[d, Decidable[p]]}, "equivalentIntroduction"[
        Construct["decideSoundness", p, d],
        InductiveRecursor[Decidable][Function[{Typed[e, Decidable[p]]}, Implies[p, Construct[DecideProposition, p, e] == "true"]],
            Function[{Typed[h, Not[p]], Typed[g, p]}, InductiveRecursor[False][Function[{Typed[f, False]}, Construct[DecideProposition, p, Construct["decidableFalse", p, h]] == "true"], h[g]]],
            Function[{Typed[h, p], Typed[g, p]}, "equalityReflexivity"["true"]], d]
    ]]
];
define["primeTest", Typed[Function[{Typed[d, NonNegativeIntegers]}, DecideProposition[PrimeQ[d]]], TypeSpecifier[{NonNegativeIntegers} -> Booleans]]];
define["divisorTest", Typed[Function[{Typed[n, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, DecideProposition[Divisible[n, d]]], TypeSpecifier[{NonNegativeIntegers, NonNegativeIntegers} -> Booleans]]];
prove["primeTestRight", ForAll[{Typed[d, NonNegativeIntegers]}, Equivalent["primeTest"[d] == "true", "Nat.Prime"[d]]],
    Function[{Typed[d, NonNegativeIntegers]}, "equivalentTransitivity"["decisionTrue"["primeDecidable"[d]], "primeMathlib"[d]]]
];
prove["divisorTestRight", ForAll[{Typed[n, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, Equivalent["divisorTest"[n, d] == "true", Construct["Dvd.dvd", NonNegativeIntegers, "Nat.instDvd", d, n]]],
    Function[{Typed[n, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, "equivalentTransitivity"["decisionTrue"["divisibleDecidable"[n, d]], "divisibleMathlib"[n, d]]]
];
prove["primePiMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, PrimePi[n] == "Nat.primeCounting"[n]], "TypeTheory.primePi_eq"["primeTest", "primeTestRight"]];
prove["primeNuMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, PrimeNu[n] == "TypeTheory.omega"[n]], "TypeTheory.primeNu_eq"["primeTest", "primeTestRight", "divisorTest", "divisorTestRight"]];
prove["primeOmegaMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, PrimeOmega[n] == "TypeTheory.bigOmega"[n]], "TypeTheory.primeOmega_eq"["primeTest", "primeTestRight", "divisorTest", "divisorTestRight"]];
prove["squareFreeMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, Equivalent[SquareFreeQ[n], "TypeTheory.squarefree"[n]]],
    Function[{Typed[n, NonNegativeIntegers]}, "equivalentTransitivity"[
        "equivalentIntroduction"[
            "conjunctionCongruence"["lessEqualToLean"[1, n], Function[{Typed[e, PrimeOmega[n] == PrimeNu[n]]},
                "equalityTransitivity"["equalitySymmetry"["primeOmegaMathlib"[n]], "equalityTransitivity"[e, "primeNuMathlib"[n]]]]],
            "conjunctionCongruence"["lessEqualFromLean"[1, n], Function[{Typed[e, "TypeTheory.bigOmega"[n] == "TypeTheory.omega"[n]]},
                "equalityTransitivity"["primeOmegaMathlib"[n], "equalityTransitivity"[e, "equalitySymmetry"["primeNuMathlib"[n]]]]]]
        ],
        "TypeTheory.squarefree_iff"[n]]]
];
prove["primePowerMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, Equivalent[PrimePowerQ[n], "TypeTheory.primePower"[n]]],
    Function[{Typed[n, NonNegativeIntegers]}, "equivalentTransitivity"[
        "equivalentIntroduction"[
            Function[{Typed[e, PrimeNu[n] == 1]}, "equalityTransitivity"["equalitySymmetry"["primeNuMathlib"[n]], e]],
            Function[{Typed[e, "TypeTheory.omega"[n] == 1]}, "equalityTransitivity"["primeNuMathlib"[n], e]]],
        "TypeTheory.primePower_iff"[n]]]
];
(* the image of a power of -1 *)
proveChain["signPowerToLean", ForAll[{Typed[n, NonNegativeIntegers]}, "integerToLean"["integerPower"["integerNegation"["integerOfNatural"[1]], n]] == "Int.pow"["Int.neg"["Int.ofNat"[1]], n]],
    {Typed[n, NonNegativeIntegers]},
    "integerPowerMathlib"["integerNegation"["integerOfNatural"[1]], n],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.pow"[z, n]], "negativeToLean"[1]]
];
prove["testToLean",
    ForAll[{TypedImplicit[p, TypeUniverse[0]], Typed[d, Decidable[p]], Typed[a, Integers], Typed[b, Integers], Typed[u, "Int"]},
        Implies[Implies[p, "integerToLean"[a] == u], Implies[Implies[Not[p], "integerToLean"[b] == u],
            "integerToLean"[InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, Integers], b, a, Construct[DecideProposition, p, d]]] == u]]],
    Function[{TypedImplicit[p, TypeUniverse[0]], Typed[d, Decidable[p]], Typed[a, Integers], Typed[b, Integers], Typed[u, "Int"], Typed[f, Implies[p, "integerToLean"[a] == u]], Typed[g, Implies[Not[p], "integerToLean"[b] == u]]},
        InductiveRecursor[Decidable][Function[{Typed[e, Decidable[p]]}, "integerToLean"[InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, Integers], b, a, Construct[DecideProposition, p, e]]] == u],
            Function[{Typed[h, Not[p]]}, g[h]], Function[{Typed[h, p]}, f[h]], d]]
];
prove["moebiusMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, "integerToLean"[MoebiusMu[n]] == "TypeTheory.mu"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, "testToLean"["squareFreeDecidable"[n], "integerPower"["integerNegation"["integerOfNatural"[1]], PrimeNu[n]], "integerOfNatural"[0], "TypeTheory.mu"[n],
        Function[{Typed[h, SquareFreeQ[n]]}, "equalityTransitivity"["signPowerToLean"[PrimeNu[n]], "equalityTransitivity"[
            "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Int.pow"["Int.neg"["Int.ofNat"[1]], z]], "primeNuMathlib"[n]],
            "TypeTheory.mu_squarefree"[n, "forward"["squareFreeMathlib"[n], h]]]]],
        Function[{Typed[h, Not[SquareFreeQ[n]]]}, "equalityTransitivity"["integerToLeanOfNatural"[0],
            "TypeTheory.mu_zero"[n, Function[{Typed[g, "TypeTheory.squarefree"[n]]}, h["backward"["squareFreeMathlib"[n], g]]]]]]]]
];
(* at 0 Mathlib's function is 0 and TypeTheory's is 1 *)
proveChain["liouvilleMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[h, 1 <= n]}, "integerToLean"[LiouvilleLambda[n]] == "TypeTheory.lambda"[n]],
    {Typed[n, NonNegativeIntegers], Typed[h, 1 <= n]},
    "signPowerToLean"[PrimeOmega[n]],
    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Int.pow"["Int.neg"["Int.ofNat"[1]], z]], "primeOmegaMathlib"[n]],
    "TypeTheory.lambda_eq"[n, "lessEqualToLean"[1, n, h]]
];

(* === integers, by their absolute value === *)
Scan[
    Function[row, With[{name = row[[1]], own = row[[2]], lean = row[[3]], natural = row[[4]]},
        proveChain[name, ForAll[{Typed[x, Integers]}, own[x] == lean["Int.natAbs"["integerToLean"[x]]]], {Typed[x, Integers]},
            natural["integerAbsoluteNatural"[x]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, lean[z]], "absoluteMathlib"[x]]]
    ]],
    {{"integerPrimeNuMathlib", PrimeNu, "TypeTheory.omega", "primeNuMathlib"}, {"integerPrimeOmegaMathlib", PrimeOmega, "TypeTheory.bigOmega", "primeOmegaMathlib"}}
];
proveChain["integerMoebiusMathlib", ForAll[{Typed[x, Integers]}, "integerToLean"[MoebiusMu[x]] == "TypeTheory.mu"["Int.natAbs"["integerToLean"[x]]]],
    {Typed[x, Integers]},
    "moebiusMathlib"["integerAbsoluteNatural"[x]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.mu"[z]], "absoluteMathlib"[x]]
];
Scan[
    Function[row, With[{name = row[[1]], own = row[[2]], lean = row[[3]], natural = row[[4]]},
        prove[name, ForAll[{Typed[x, Integers]}, Equivalent[own[x], lean["Int.natAbs"["integerToLean"[x]]]]],
            Function[{Typed[x, Integers]}, Construct["equalitySubstitution", NonNegativeIntegers, Function[{Typed[z, NonNegativeIntegers]}, Equivalent[own["integerAbsoluteNatural"[x]], lean[z]]],
                "integerAbsoluteNatural"[x], "Int.natAbs"["integerToLean"[x]], "absoluteMathlib"[x], natural["integerAbsoluteNatural"[x]]]]]
    ]],
    {
        {"integerPrimePowerMathlib", PrimePowerQ, "TypeTheory.primePower", "primePowerMathlib"},
        {"integerCompositeMathlib", CompositeQ, "TypeTheory.Composite", "compositeMathlib"},
        {"squareFreeOfAbsolute", SquareFreeQ, "TypeTheory.squarefree", "squareFreeMathlib"}
    }
];
prove["integerSquareFreeMathlib", ForAll[{Typed[x, Integers]}, Equivalent[SquareFreeQ[x], "TypeTheory.integerSquarefree"["integerToLean"[x]]]],
    Function[{Typed[x, Integers]}, "equivalentTransitivity"["squareFreeOfAbsolute"[x], "TypeTheory.integerSquarefree_iff"["integerToLean"[x]]]]
];
(* a function of the integers from 0, constant below *)
native["NumberTheory/Decisions.wl"];
prove["integerPrimePiMathlib", ForAll[{Typed[x, Integers]}, PrimePi[x] == "Nat.primeCounting"["Int.toNat"["integerToLean"[x]]]],
    Function[{Typed[x, Integers]}, "naturalDecision"["integerLessEqualDecidable"["integerAddition"[x, "integerOfNatural"[1]], "integerOfNatural"[0]], 0, PrimePi["integerAbsoluteNatural"[x]],
        "Nat.primeCounting"["Int.toNat"["integerToLean"[x]]],
        Function[{Typed[h, "integerLess"[x, "integerOfNatural"[0]]]}, "equalityTransitivity"["primePiMathlib"[0],
            "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Nat.primeCounting"[z]], "TypeTheory.toNat_negative"["integerToLean"[x], "forward"["lessZeroToLean"[x], h]]]]],
        Function[{Typed[h, Not["integerLess"[x, "integerOfNatural"[0]]]]}, "equalityTransitivity"["primePiMathlib"["integerAbsoluteNatural"[x]],
            "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Nat.primeCounting"[z]], "equalityTransitivity"["absoluteMathlib"[x],
                "TypeTheory.toNat_nonnegative"["integerToLean"[x], Function[{Typed[g, "TypeTheory.less"["integerToLean"[x], "Int.ofNat"[0]]]}, h["backward"["lessZeroToLean"[x], g]]]]]]]]]]
];
