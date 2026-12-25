(* The sum of the first or last digits, FromDigits, QuotientRemainder and NumeratorDenominator with lists of integers,
   NextPrime[x, k] and the Fibonacci and Lucas polynomials. Needs DigitFunctions.wl and Searches.wl in store. *)
prove["digitSumOfFirstMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[k, Integers], Typed[h, 2 <= b]}, DigitSum[n, b, k] == "TypeTheory.digitSumOf"[n, b, "integerToLean"[k]]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[k, Integers], Typed[h, 2 <= b]}, "naturalDecision"["integerLessEqualDecidable"["integerOfNatural"[0], k], DigitSum[Quotient[n, b^Subtract[IntegerLength[n, b], "integerAbsoluteNatural"[k]]], b], DigitSum[Mod[n, b^"integerAbsoluteNatural"[k]], b], "TypeTheory.digitSumOf"[n, b, "integerToLean"[k]],
        Function[{Typed[g, "integerLessEqual"["integerOfNatural"[0], k]]}, "equalityTransitivity"["digitSumInBaseMathlib"[Quotient[n, b^Subtract[IntegerLength[n, b], "integerAbsoluteNatural"[k]]], b, h],
        "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.digitSum"[Quotient[n, b^Subtract[z, "integerAbsoluteNatural"[k]]], b]], "integerLengthMathlib"[n, b, h]],
        "TypeTheory.digitSum_first"[n, b, "lessEqualToLean"[2, b, h], "integerToLean"[k], "integerAbsoluteNatural"[k], "absoluteMathlib"[k], "forward"["zeroLessEqualToLean"[k], g]]]]],
        Function[{Typed[g, Not["integerLessEqual"["integerOfNatural"[0], k]]]}, "equalityTransitivity"["digitSumInBaseMathlib"[Mod[n, b^"integerAbsoluteNatural"[k]], b, h],
        "TypeTheory.digitSum_last"[n, b, "lessEqualToLean"[2, b, h], "integerToLean"[k], "integerAbsoluteNatural"[k], "absoluteMathlib"[k], "contraposition"["zeroLessEqualToLean"[k], g]]]]]]
];
prove["integerDigitSumOfFirstMathlib", ForAll[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[k, Integers], Typed[h, 2 <= b]}, DigitSum[x, b, k] == "TypeTheory.digitSumOf"["Int.natAbs"["integerToLean"[x]], b, "integerToLean"[k]]],
    Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[k, Integers], Typed[h, 2 <= b]}, "equalityTransitivity"["digitSumOfFirstMathlib"["integerAbsoluteNatural"[x], b, k, h],
        "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.digitSumOf"[z, b, "integerToLean"[k]]], "absoluteMathlib"[x]]]]
];

(* === lists of integers === *)
define["integerListToLean", Typed[
    Function[{Typed[l, {Integers}]}, InductiveRecursor[List][Function[{Typed[r, {Integers}]}, {"Int"}], "{}", Function[{Typed[x, Integers], Typed[rest, {Integers}], Typed[r, {"Int"}]}, "Prepend"["integerToLean"[x], r]], l]],
    TypeSpecifier[{{Integers}} -> {"Int"}]
]];
prove["digitStepToLean", ForAll[{Typed[v, Integers], Typed[b, NonNegativeIntegers], Typed[d, Integers]}, "integerToLean"["integerAddition"["integerMultiplication"[v, "integerOfNatural"[b]], d]] == "Int.add"["Int.mul"["integerToLean"[v], "Int.ofNat"[b]], "integerToLean"[d]]],
    Function[{Typed[v, Integers], Typed[b, NonNegativeIntegers], Typed[d, Integers]}, "equalityTransitivity"["integerToLeanAddition"["integerMultiplication"[v, "integerOfNatural"[b]], d],
        "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"[z, "integerToLean"[d]]], "integerToLeanMultiplication"[v, "integerOfNatural"[b]]],
        "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"["Int.mul"["integerToLean"[v], z], "integerToLean"[d]]], "integerToLeanOfNatural"[b]]]]]
];
prove["digitValueToLean", ForAll[{Typed[b, NonNegativeIntegers], Typed[l, {Integers}]}, ForAll[{Typed[v, Integers]}, "integerToLean"[InductiveRecursor[List][Function[{Typed[r, {Integers}]}, TypeSpecifier[{Integers} -> Integers]], Function[{Typed[value, Integers]}, value], Function[{Typed[d, Integers], Typed[rest, {Integers}], Typed[continue, TypeSpecifier[{Integers} -> Integers]], Typed[value, Integers]}, continue["integerAddition"["integerMultiplication"[value, "integerOfNatural"[b]], d]]], l, v]] == "TypeTheory.integerValueFrom"[b, "integerListToLean"[l], "integerToLean"[v]]]],
    Function[{Typed[b, NonNegativeIntegers], Typed[l, {Integers}]}, InductiveRecursor[List][Function[{Typed[t, {Integers}]}, ForAll[{Typed[v, Integers]}, "integerToLean"[InductiveRecursor[List][Function[{Typed[r, {Integers}]}, TypeSpecifier[{Integers} -> Integers]], Function[{Typed[value, Integers]}, value], Function[{Typed[d, Integers], Typed[rest, {Integers}], Typed[continue, TypeSpecifier[{Integers} -> Integers]], Typed[value, Integers]}, continue["integerAddition"["integerMultiplication"[value, "integerOfNatural"[b]], d]]], t, v]] == "TypeTheory.integerValueFrom"[b, "integerListToLean"[t], "integerToLean"[v]]]],
        Function[{Typed[v, Integers]}, "equalityReflexivity"["integerToLean"[v]]],
        Function[{Typed[d, Integers], Typed[rest, {Integers}], Typed[ih, ForAll[{Typed[v, Integers]}, "integerToLean"[InductiveRecursor[List][Function[{Typed[r, {Integers}]}, TypeSpecifier[{Integers} -> Integers]], Function[{Typed[value, Integers]}, value], Function[{Typed[d, Integers], Typed[rest, {Integers}], Typed[continue, TypeSpecifier[{Integers} -> Integers]], Typed[value, Integers]}, continue["integerAddition"["integerMultiplication"[value, "integerOfNatural"[b]], d]]], rest, v]] == "TypeTheory.integerValueFrom"[b, "integerListToLean"[rest], "integerToLean"[v]]]], Typed[v, Integers]}, "equalityTransitivity"[ih["integerAddition"["integerMultiplication"[v, "integerOfNatural"[b]], d]],
            "equalityCongruence"[Function[{Typed[z, "Int"]}, "TypeTheory.integerValueFrom"[b, "integerListToLean"[rest], z]], "digitStepToLean"[v, b, d]]]],
        l]]
];
prove["integerFromDigitsInBaseMathlib", ForAll[{Typed[l, {Integers}], Typed[b, NonNegativeIntegers]}, "integerToLean"[FromDigits[l, b]] == "TypeTheory.integerFromDigits"["integerListToLean"[l], b]],
    Function[{Typed[l, {Integers}], Typed[b, NonNegativeIntegers]}, "equalityTransitivity"["digitValueToLean"[b, l, "integerOfNatural"[0]],
        "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "TypeTheory.integerValueFrom"[b, "integerListToLean"[l], z]], "integerToLeanOfNatural"[0]],
        "TypeTheory.integerFromDigits_eq"["integerListToLean"[l], b]]]]
];
prove["integerFromDigitsMathlib", ForAll[{Typed[l, {Integers}]}, "integerToLean"[FromDigits[l]] == "TypeTheory.integerFromDigits"["integerListToLean"[l], 10]],
    Function[{Typed[l, {Integers}]}, "integerFromDigitsInBaseMathlib"[l, 10]]
];
prove["integerQuotientRemainderMathlib", ForAll[{Typed[x, Integers], Typed[y, Integers]}, "integerListToLean"[QuotientRemainder[x, y]] == "TypeTheory.integerQuotientRemainder"["integerToLean"[x], "integerToLean"[y]]],
    Function[{Typed[x, Integers], Typed[y, Integers]}, "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "Prepend"[z, "Prepend"["integerToLean"[Mod[x, y]], "{}"]]], "integerQuotientMathlib"[x, y]],
        "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "Prepend"["Int.fdiv"["integerToLean"[x], "integerToLean"[y]], "Prepend"[z, "{}"]]], "integerModMathlib"[x, y]],
        "TypeTheory.integerQuotientRemainder_eq"["integerToLean"[x], "integerToLean"[y]]]]]
];
prove["numeratorDenominatorMathlib", ForAll[{Typed[x, Rationals]}, "integerListToLean"[NumeratorDenominator[x]] == "TypeTheory.numeratorDenominator"["rationalToLean"[x]]],
    Function[{Typed[x, Rationals]}, "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "Prepend"[z, "Prepend"["integerToLean"["integerOfNatural"[Denominator[x]]], "{}"]]], "numeratorMathlib"[x]],
        "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "Prepend"["Rat.num"["rationalToLean"[x]], "Prepend"[z, "{}"]]], "positiveValueToLean"[Denominator[x], "Rat.den"["rationalToLean"[x]], "denominatorMathlib"[x]]],
        "TypeTheory.numeratorDenominator_eq"["rationalToLean"[x]]]]]
];

(* === k primes further === *)
prove["integerNextPrimeValue", ForAll[{Typed[x, Integers]}, "integerToLean"[NextPrime[x]] == "TypeTheory.integerNextPrime"["integerToLean"[x]]],
    Function[{Typed[x, Integers]}, "TypeTheory.integerNextPrime_eq"["integerToLean"[x], "integerToLean"[NextPrime[x]], "integerNextPrimeMathlib"[x]]]
];
prove["primeStepsToLean", ForAll[{Typed[x, Integers], Typed[k, Integers], Typed[n, NonNegativeIntegers]}, "integerToLean"[InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, Integers], x, Function[{Typed[j, NonNegativeIntegers], Typed[q, Integers]}, If["integerLessEqual"["integerOfNatural"[0], k], NextPrime[q], "integerNegation"[NextPrime["integerNegation"[q]]]]], n]] == "TypeTheory.primesFrom"["integerToLean"[x], "integerToLean"[k], n]],
    Function[{Typed[x, Integers], Typed[k, Integers], Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][Function[{Typed[m, NonNegativeIntegers]}, "integerToLean"[InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, Integers], x, Function[{Typed[j, NonNegativeIntegers], Typed[q, Integers]}, If["integerLessEqual"["integerOfNatural"[0], k], NextPrime[q], "integerNegation"[NextPrime["integerNegation"[q]]]]], m]] == "TypeTheory.primesFrom"["integerToLean"[x], "integerToLean"[k], m]],
        "TypeTheory.primesFrom_zero"["integerToLean"[x], "integerToLean"[k]],
        Function[{Typed[i, NonNegativeIntegers], Typed[ih, "integerToLean"[InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, Integers], x, Function[{Typed[j, NonNegativeIntegers], Typed[q, Integers]}, If["integerLessEqual"["integerOfNatural"[0], k], NextPrime[q], "integerNegation"[NextPrime["integerNegation"[q]]]]], i]] == "TypeTheory.primesFrom"["integerToLean"[x], "integerToLean"[k], i]]}, "decisionToLean"["integerLessEqualDecidable"["integerOfNatural"[0], k], NextPrime[InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, Integers], x, Function[{Typed[j, NonNegativeIntegers], Typed[q, Integers]}, If["integerLessEqual"["integerOfNatural"[0], k], NextPrime[q], "integerNegation"[NextPrime["integerNegation"[q]]]]], i]], "integerNegation"[NextPrime["integerNegation"[InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, Integers], x, Function[{Typed[j, NonNegativeIntegers], Typed[q, Integers]}, If["integerLessEqual"["integerOfNatural"[0], k], NextPrime[q], "integerNegation"[NextPrime["integerNegation"[q]]]]], i]]]], "TypeTheory.primesFrom"["integerToLean"[x], "integerToLean"[k], i + 1],
            Function[{Typed[h, "integerLessEqual"["integerOfNatural"[0], k]]}, "equalityTransitivity"["integerNextPrimeValue"[InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, Integers], x, Function[{Typed[j, NonNegativeIntegers], Typed[q, Integers]}, If["integerLessEqual"["integerOfNatural"[0], k], NextPrime[q], "integerNegation"[NextPrime["integerNegation"[q]]]]], i]],
        "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "TypeTheory.integerNextPrime"[z]], ih],
        "TypeTheory.primesFrom_up"["integerToLean"[x], "integerToLean"[k], i, "forward"["zeroLessEqualToLean"[k], h]]]]],
            Function[{Typed[h, Not["integerLessEqual"["integerOfNatural"[0], k]]]}, "equalityTransitivity"["integerToLeanNegation"[NextPrime["integerNegation"[InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, Integers], x, Function[{Typed[j, NonNegativeIntegers], Typed[q, Integers]}, If["integerLessEqual"["integerOfNatural"[0], k], NextPrime[q], "integerNegation"[NextPrime["integerNegation"[q]]]]], i]]]],
        "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.neg"[z]], "integerNextPrimeValue"["integerNegation"[InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, Integers], x, Function[{Typed[j, NonNegativeIntegers], Typed[q, Integers]}, If["integerLessEqual"["integerOfNatural"[0], k], NextPrime[q], "integerNegation"[NextPrime["integerNegation"[q]]]]], i]]]],
        "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.neg"["TypeTheory.integerNextPrime"[z]]], "integerToLeanNegation"[InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, Integers], x, Function[{Typed[j, NonNegativeIntegers], Typed[q, Integers]}, If["integerLessEqual"["integerOfNatural"[0], k], NextPrime[q], "integerNegation"[NextPrime["integerNegation"[q]]]]], i]]],
        "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.neg"["TypeTheory.integerNextPrime"["Int.neg"[z]]]], ih],
        "TypeTheory.primesFrom_down"["integerToLean"[x], "integerToLean"[k], i, "contraposition"["zeroLessEqualToLean"[k], h]]]]]]]]],
        n]]
];
prove["integerNextPrimeByCountMathlib", ForAll[{Typed[x, Integers], Typed[k, Integers]}, "integerToLean"[NextPrime[x, k]] == "TypeTheory.primesFrom"["integerToLean"[x], "integerToLean"[k], "Int.natAbs"["integerToLean"[k]]]],
    Function[{Typed[x, Integers], Typed[k, Integers]}, "equalityTransitivity"["primeStepsToLean"[x, k, "integerAbsoluteNatural"[k]],
        "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.primesFrom"["integerToLean"[x], "integerToLean"[k], z]], "absoluteMathlib"[k]]]]
];

(* === polynomials === *)
prove["fibonacciPolynomialMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[x, NonNegativeIntegers]}, Fibonacci[n, x] == "TypeTheory.fibonacciPolynomial"[n, x]],
    Function[{Typed[n, NonNegativeIntegers], Typed[x, NonNegativeIntegers]}, "TypeTheory.fibonacciPolynomial_eq"[n, x]]
];
prove["lucasPolynomialMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[x, NonNegativeIntegers]}, LucasL[n, x] == "TypeTheory.lucasPolynomial"[n, x]],
    Function[{Typed[n, NonNegativeIntegers], Typed[x, NonNegativeIntegers]}, "TypeTheory.lucasPolynomial_eq"[n, x]]
];
