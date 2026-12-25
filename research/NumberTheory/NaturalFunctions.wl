(* functions of TypeTheory's "NumberTheory" on the natural numbers are Mathlib's, for all arguments, added to store by
   BridgeChecks.wl's prove. The theorems of NaturalFunctions.lean are about transcriptions of TypeTheory's definitions: the
   kernel accepts one here only where TypeTheory's own definition unfolds to the transcription, and where it doesn't, as
   for GCD, the two are proved equal first. *)
prove["modMathlib", ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Mod[a, b] == "Nat.mod"[a, b]], "TypeTheory.mod_eq"];
prove["quotientMathlib", ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Quotient[a, b] == "Nat.div"[a, b]], "TypeTheory.quotient_eq"];
prove["powerModMathlib", ForAll[{Typed[a, NonNegativeIntegers], Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, PowerMod[a, n, m] == "Nat.mod"[a^n, m]], "TypeTheory.powerMod_eq"];
prove["divisibleMathlib", ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Equivalent[Divisible[a, b], Construct["Dvd.dvd", NonNegativeIntegers, "Nat.instDvd", b, a]]], "TypeTheory.divisible_iff"];
(* GCD's own recursion decides b == 0, where the transcription tests it: on 0 and on a successor both compute *)
prove["gcdFuelTranscription", ForAll[{Typed[k, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "gcdFuel"[k, a, b] == "TypeTheory.gcdFuel"[k, a, b]],
    Function[{Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "gcdFuel"[i, a, b] == "TypeTheory.gcdFuel"[i, a, b]]],
        Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "equalityReflexivity"[a]],
        Function[{Typed[i, NonNegativeIntegers], Typed[ih, ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "gcdFuel"[i, a, b] == "TypeTheory.gcdFuel"[i, a, b]]], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]},
            InductiveRecursor[NonNegativeIntegers][Function[{Typed[j, NonNegativeIntegers]}, "gcdFuel"[i + 1, a, j] == "TypeTheory.gcdFuel"[i + 1, a, j]], "equalityReflexivity"[a],
                Function[{Typed[j, NonNegativeIntegers], Typed[h, "gcdFuel"[i + 1, a, j] == "TypeTheory.gcdFuel"[i + 1, a, j]]}, ih[j + 1, Mod[a, j + 1]]], b]],
        k
    ]]
];
prove["gcdMathlib", ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, GCD[a, b] == "Nat.gcd"[a, b]],
    Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "equalityTransitivity"["gcdFuelTranscription"[b + 1, a, b], "TypeTheory.gcd_eq"[a, b]]]];
prove["lcmMathlib", ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, LCM[a, b] == "Nat.lcm"[a, b]],
    Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "equalityTransitivity"[
        "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, Quotient[a b, z]], "gcdFuelTranscription"[b + 1, a, b]], "TypeTheory.lcm_eq"[a, b]]]
];
prove["coprimeMathlib", ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Equivalent[CoprimeQ[a, b], "Nat.Coprime"[a, b]]],
    Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Construct["equalitySubstitution", NonNegativeIntegers, Function[{Typed[z, NonNegativeIntegers]}, Equivalent[z == 1, "Nat.Coprime"[a, b]]],
        "TypeTheory.gcd"[a, b], GCD[a, b], "equalitySymmetry"["gcdFuelTranscription"[b + 1, a, b]], "TypeTheory.coprime_iff"[a, b]]]
];
native["IntegerConversion/OrderConversion.wl"];
prove["primeMathlib", ForAll[{Typed[p, NonNegativeIntegers]}, Equivalent[PrimeQ[p], "Nat.Prime"[p]]],
    Function[{Typed[p, NonNegativeIntegers]}, "equivalentIntroduction"[
        Function[{Typed[h, PrimeQ[p]]}, InductiveRecursor[And][
            Function[{Typed[w, PrimeQ[p]]}, "Nat.Prime"[p]],
            Function[{Typed[l, 2 <= p], Typed[g, ForAll[{Typed[d, NonNegativeIntegers]}, Implies[Divisible[p, d], d == 1 || d == p]]]},
                "TypeTheory.prime_of"[p, "lessEqualToLean"[2, p, l], g]], h]],
        Function[{Typed[h, "Nat.Prime"[p]]}, "andIntroduction"["lessEqualFromLean"[2, p, "TypeTheory.prime_two_le"[p, h]], "TypeTheory.prime_divisor"[p, h]]]
    ]]
];
prove["fibonacciMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, Fibonacci[n] == "Nat.fib"[n]], "TypeTheory.fibonacci_eq"];
prove["factorial2Mathlib", ForAll[{Typed[n, NonNegativeIntegers]}, Factorial2[n] == "Nat.doubleFactorial"[n]], "TypeTheory.factorial2_eq"];
prove["subfactorialMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, Subfactorial[n] == "numDerangements"[n]], "TypeTheory.subfactorial_eq"];
prove["stirlingS2Mathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, StirlingS2[n, k] == "Nat.stirlingSecond"[n, k]], "TypeTheory.stirlingS2_eq"];
prove["divisorSigmaMathlib", ForAll[{Typed[k, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, DivisorSigma[k, n] == "TypeTheory.sigma"[k, n]], "TypeTheory.divisorSigma_eq"];
(* EulerPhi[n] counts to n: its count to m is the transcription's, by recursion on m *)
prove["coprimeCountTranscription",
    ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers], 0,
        Function[{Typed[d, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], s, s + 1, "equal"[GCD[d + 1, n], 1]]], m] == "TypeTheory.coprimeCount"[n, m]],
    Function[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers], 0,
            Function[{Typed[d, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], s, s + 1, "equal"[GCD[d + 1, n], 1]]], i] == "TypeTheory.coprimeCount"[n, i]],
        "equalityReflexivity"[0],
        Function[{Typed[i, NonNegativeIntegers], Typed[ih, InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers], 0,
            Function[{Typed[d, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], s, s + 1, "equal"[GCD[d + 1, n], 1]]], i] == "TypeTheory.coprimeCount"[n, i]]},
            "equalityTransitivity"[
                "equalityCongruence"[Function[{Typed[s, NonNegativeIntegers]}, InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], s, s + 1, "equal"[GCD[i + 1, n], 1]]], ih],
                "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], "TypeTheory.coprimeCount"[n, i], "TypeTheory.coprimeCount"[n, i] + 1, "equal"[z, 1]]],
                    "gcdFuelTranscription"[n + 1, i + 1, n]]]],
        m
    ]]
];
prove["eulerPhiMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, EulerPhi[n] == "Nat.totient"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, "equalityTransitivity"["coprimeCountTranscription"[n, n], "TypeTheory.eulerPhi_eq"[n]]]];
(* Binomial is Nat.choose by the recursion on both arguments; the Lean theorem is about Nat.choose *)
prove["binomialMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Binomial[n, k] == "Nat.choose"[n, k]],
    Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, ForAll[{Typed[k, NonNegativeIntegers]}, Binomial[i, k] == "Nat.choose"[i, k]]],
        Function[{Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][Function[{Typed[j, NonNegativeIntegers]}, Binomial[0, j] == "Nat.choose"[0, j]], "equalityReflexivity"[1],
            Function[{Typed[j, NonNegativeIntegers], Typed[h, Binomial[0, j] == "Nat.choose"[0, j]]}, "equalityReflexivity"[0]], k]],
        Function[{Typed[i, NonNegativeIntegers], Typed[ih, ForAll[{Typed[k, NonNegativeIntegers]}, Binomial[i, k] == "Nat.choose"[i, k]]], Typed[k, NonNegativeIntegers]},
            InductiveRecursor[NonNegativeIntegers][Function[{Typed[j, NonNegativeIntegers]}, Binomial[i + 1, j] == "Nat.choose"[i + 1, j]], "equalityReflexivity"[1],
                Function[{Typed[j, NonNegativeIntegers], Typed[h, Binomial[i + 1, j] == "Nat.choose"[i + 1, j]]}, "equalityTransitivity"[
                    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, z + Binomial[i, j + 1]], ih[j]],
                    "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Nat.choose"[i, j] + z], ih[j + 1]]]], k]],
        n
    ]]
];
prove["catalanMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, CatalanNumber[n] == "catalan"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, "equalityTransitivity"[
        "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, Quotient[z, n + 1]], "binomialMathlib"[2 n, n]], "TypeTheory.catalan_eq"[n]]]
];
prove["factorialPowerMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, FactorialPower[n, k] == "Nat.descFactorial"[n, k]], "TypeTheory.factorialPower_eq"];
prove["hyperfactorialMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, Hyperfactorial[n] == "TypeTheory.powerProduct"[n]], "TypeTheory.hyperfactorial_eq"];
(* the two directions of an equivalence *)
prove["forward", ForAll[{TypedImplicit[p, TypeUniverse[0]], TypedImplicit[q, TypeUniverse[0]]}, Implies[Equivalent[p, q], Implies[p, q]]],
    Function[{TypedImplicit[p, TypeUniverse[0]], TypedImplicit[q, TypeUniverse[0]], Typed[e, Equivalent[p, q]]}, InductiveRecursor[Equivalent][
        Function[{Typed[w, Equivalent[p, q]]}, Implies[p, q]], Function[{Typed[f, Implies[p, q]], Typed[g, Implies[q, p]]}, f], e]]
];
prove["backward", ForAll[{TypedImplicit[p, TypeUniverse[0]], TypedImplicit[q, TypeUniverse[0]]}, Implies[Equivalent[p, q], Implies[q, p]]],
    Function[{TypedImplicit[p, TypeUniverse[0]], TypedImplicit[q, TypeUniverse[0]], Typed[e, Equivalent[p, q]]}, InductiveRecursor[Equivalent][
        Function[{Typed[w, Equivalent[p, q]]}, Implies[q, p]], Function[{Typed[f, Implies[p, q]], Typed[g, Implies[q, p]]}, g], e]]
];
(* a conjunction with one side replaced by an equivalent *)
prove["conjunctionCongruence",
    ForAll[{TypedImplicit[a, TypeUniverse[0]], TypedImplicit[b, TypeUniverse[0]], TypedImplicit[p, TypeUniverse[0]], TypedImplicit[q, TypeUniverse[0]]},
        Implies[Implies[a, b], Implies[Implies[p, q], Implies[a && p, b && q]]]],
    Function[{TypedImplicit[a, TypeUniverse[0]], TypedImplicit[b, TypeUniverse[0]], TypedImplicit[p, TypeUniverse[0]], TypedImplicit[q, TypeUniverse[0]], Typed[f, Implies[a, b]], Typed[g, Implies[p, q]], Typed[h, a && p]},
        InductiveRecursor[And][Function[{Typed[w, a && p]}, b && q], Function[{Typed[x, a], Typed[y, p]}, "andIntroduction"[f[x], g[y]]], h]]
];
prove["compositeMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, Equivalent[CompositeQ[n], "TypeTheory.Composite"[n]]],
    Function[{Typed[n, NonNegativeIntegers]}, "equivalentIntroduction"[
        "conjunctionCongruence"["lessEqualToLean"[2, n], Function[{Typed[h, Not[PrimeQ[n]]], Typed[k, "Nat.Prime"[n]]}, h["backward"["primeMathlib"[n], k]]]],
        "conjunctionCongruence"["lessEqualFromLean"[2, n], Function[{Typed[h, Not["Nat.Prime"[n]]], Typed[k, PrimeQ[n]]}, h["forward"["primeMathlib"[n], k]]]]
    ]]
];
prove["perfectMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, Equivalent[PerfectNumberQ[n], "Nat.Perfect"[n]]],
    Function[{Typed[n, NonNegativeIntegers]}, "equivalentIntroduction"[
        Function[{Typed[h, PerfectNumberQ[n]]}, "forward"["TypeTheory.perfect_iff"[n],
            "conjunctionCongruence"["lessEqualToLean"[1, n], Function[{Typed[e, DivisorSigma[1, n] == 2 n]}, "equalityTransitivity"["equalitySymmetry"["divisorSigmaMathlib"[1, n]], e]], h]]],
        Function[{Typed[h, "Nat.Perfect"[n]]},
            "conjunctionCongruence"["lessEqualFromLean"[1, n], Function[{Typed[e, "TypeTheory.sigma"[1, n] == 2 n]}, "equalityTransitivity"["divisorSigmaMathlib"[1, n], e]], "backward"["TypeTheory.perfect_iff"[n], h]]]
    ]]
];
prove["mersenneMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, Equivalent[MersennePrimeExponentQ[n], "Nat.Prime"[Subtract[2^n, 1]]]],
    Function[{Typed[n, NonNegativeIntegers]}, "primeMathlib"[Subtract[2^n, 1]]]];
