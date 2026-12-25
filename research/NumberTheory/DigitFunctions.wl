(* TypeTheory's functions of digits and of divisors, many of them lists, are Mathlib's or are made of Mathlib's by a
   definition in DigitFunctions.lean. The base is 2 or more. Needs IntegerCounting.wl in store. *)

prove["digitsPaddedMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[l, NonNegativeIntegers], Typed[h, 2 <= b]}, IntegerDigits[n, b, l] == "TypeTheory.paddedDigits"[n, b, l]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[l, NonNegativeIntegers], Typed[h, 2 <= b]}, "TypeTheory.paddedDigits_eq"[n, b, l, "lessEqualToLean"[2, b, h]]]
];
prove["digitCountMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[d, NonNegativeIntegers], Typed[h, 2 <= b]}, DigitCount[n, b, d] == "TypeTheory.digitCount"[n, b, d]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[d, NonNegativeIntegers], Typed[h, 2 <= b]}, "TypeTheory.digitCount_eq"[n, b, d, "lessEqualToLean"[2, b, h]]]
];
prove["digitCountsInBaseMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, DigitCount[n, b] == "TypeTheory.digitCounts"[n, b]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, "TypeTheory.digitCounts_eq"[n, b, "lessEqualToLean"[2, b, h]]]
];
prove["digitInBaseMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, NumberDigit[n, k, b] == "TypeTheory.digit"[n, k, b]],
    Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, "TypeTheory.digit_eq"[n, k, b, "lessEqualToLean"[2, b, h]]]
];
prove["reverseInBaseMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, IntegerReverse[n, b] == "TypeTheory.reverseDigits"[n, b]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, "TypeTheory.reverseDigits_eq"[n, b, "lessEqualToLean"[2, b, h]]]
];
prove["reversePaddedMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[l, NonNegativeIntegers], Typed[h, 2 <= b]}, IntegerReverse[n, b, l] == "TypeTheory.reversePadded"[n, b, l]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[l, NonNegativeIntegers], Typed[h, 2 <= b]}, "TypeTheory.reversePadded_eq"[n, b, l, "lessEqualToLean"[2, b, h]]]
];
prove["fromDigitsInBaseMathlib", ForAll[{Typed[l, {NonNegativeIntegers}], Typed[b, NonNegativeIntegers]}, FromDigits[l, b] == "TypeTheory.fromDigits"[l, b]],
    Function[{Typed[l, {NonNegativeIntegers}], Typed[b, NonNegativeIntegers]}, "TypeTheory.fromDigits_eq"[l, b]]
];
(* base 10 *)
prove["fromDigitsMathlib", ForAll[{Typed[l, {NonNegativeIntegers}]}, FromDigits[l] == "TypeTheory.fromDigits"[l, 10]],
    Function[{Typed[l, {NonNegativeIntegers}]}, "fromDigitsInBaseMathlib"[l, 10]]
];
prove["digitsMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, IntegerDigits[n] == "TypeTheory.digits"[n, 10]],
    Function[{Typed[n, NonNegativeIntegers]}, "digitsInBaseMathlib"[n, 10, "twoLessTen"]]
];
prove["digitSumMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, DigitSum[n] == "TypeTheory.digitSum"[n, 10]],
    Function[{Typed[n, NonNegativeIntegers]}, "digitSumInBaseMathlib"[n, 10, "twoLessTen"]]
];
prove["digitCountsMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, DigitCount[n] == "TypeTheory.digitCounts"[n, 10]],
    Function[{Typed[n, NonNegativeIntegers]}, "digitCountsInBaseMathlib"[n, 10, "twoLessTen"]]
];
prove["reverseMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, IntegerReverse[n] == "TypeTheory.reverseDigits"[n, 10]],
    Function[{Typed[n, NonNegativeIntegers]}, "reverseInBaseMathlib"[n, 10, "twoLessTen"]]
];
prove["digitMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, NumberDigit[n, k] == "TypeTheory.digit"[n, k, 10]],
    Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, "digitInBaseMathlib"[n, k, 10, "twoLessTen"]]
];
(* base 2 *)
prove["thueMorseMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, ThueMorse[n] == "TypeTheory.thueMorse"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, Mod[z, 2]], "digitCountMathlib"[n, 2, 1, "twoLessTwo"]], "TypeTheory.thueMorse_eq"[n]]]
];
prove["pairParityToLean", ForAll[{Typed[n, NonNegativeIntegers]}, Mod[DigitCount[BitAnd[n, Quotient[n, 2]], 2, 1], 2] == Mod["TypeTheory.digitCount"["Nat.land"[n, Quotient[n, 2]], 2, 1], 2]],
    Function[{Typed[n, NonNegativeIntegers]}, "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, Mod[z, 2]], "digitCountMathlib"[BitAnd[n, Quotient[n, 2]], 2, 1, "twoLessTwo"]],
        "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, Mod["TypeTheory.digitCount"[z, 2, 1], 2]], "bitAndMathlib"[n, Quotient[n, 2]]]]]
];
prove["rudinShapiroMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, "integerToLean"[RudinShapiro[n]] == "TypeTheory.rudinShapiro"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, "decisionToLean"["naturalNumberEqualityDecidable"[Mod[DigitCount[BitAnd[n, Quotient[n, 2]], 2, 1], 2], 0], "integerOfNatural"[1], "integerNegation"["integerOfNatural"[1]], "TypeTheory.rudinShapiro"[n],
        Function[{Typed[e, Mod[DigitCount[BitAnd[n, Quotient[n, 2]], 2, 1], 2] == 0]}, "equalityTransitivity"["integerToLeanOfNatural"[1], "TypeTheory.rudin_even"[n, "equalityTransitivity"["equalitySymmetry"["pairParityToLean"[n]], e]]]],
        Function[{Typed[e, Not[Mod[DigitCount[BitAnd[n, Quotient[n, 2]], 2, 1], 2] == 0]]}, "equalityTransitivity"["negativeToLean"[1], "TypeTheory.rudin_odd"[n, Function[{Typed[g, Mod["TypeTheory.digitCount"["Nat.land"[n, Quotient[n, 2]], 2, 1], 2] == 0]}, e["equalityTransitivity"["pairParityToLean"[n], g]]]]]]]]
];

(* === divisors: TypeTheory decides each candidate, so its loop is followed here and not transcribed === *)
prove["divisorsMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, Divisors[n] == "TypeTheory.divisors"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, "equalityTransitivity"[
        InductiveRecursor[NonNegativeIntegers][Function[{Typed[m, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, {NonNegativeIntegers}], "{}", Function[{Typed[d, NonNegativeIntegers], Typed[divisors, {NonNegativeIntegers}]}, If[Divisible[n, d + 1], Append[divisors, d + 1], divisors]], m] == "TypeTheory.divisorsTo"[n, m]],
            "TypeTheory.divisorsTo_zero"[n],
            Function[{Typed[j, NonNegativeIntegers], Typed[ih, InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, {NonNegativeIntegers}], "{}", Function[{Typed[d, NonNegativeIntegers], Typed[divisors, {NonNegativeIntegers}]}, If[Divisible[n, d + 1], Append[divisors, d + 1], divisors]], j] == "TypeTheory.divisorsTo"[n, j]]}, "listDecision"["divisibleDecidable"[n, j + 1],
                Append[InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, {NonNegativeIntegers}], "{}", Function[{Typed[d, NonNegativeIntegers], Typed[divisors, {NonNegativeIntegers}]}, If[Divisible[n, d + 1], Append[divisors, d + 1], divisors]], j], j + 1], InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, {NonNegativeIntegers}], "{}", Function[{Typed[d, NonNegativeIntegers], Typed[divisors, {NonNegativeIntegers}]}, If[Divisible[n, d + 1], Append[divisors, d + 1], divisors]], j], "TypeTheory.divisorsTo"[n, j + 1],
                Function[{Typed[h, Divisible[n, j + 1]]}, "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, {NonNegativeIntegers}]}, Append[z, j + 1]], ih], "TypeTheory.divisorsTo_yes"[n, j, h]]],
                Function[{Typed[h, Not[Divisible[n, j + 1]]]}, "equalityTransitivity"[ih, "TypeTheory.divisorsTo_no"[n, j, h]]]]],
            n],
        "TypeTheory.divisorsTo_eq"[n]]]
];
prove["divisorSumMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[f, TypeSpecifier[{NonNegativeIntegers} -> NonNegativeIntegers]]}, DivisorSum[n, f] == "TypeTheory.divisorSumOf"[n, f]],
    Function[{Typed[n, NonNegativeIntegers], Typed[f, TypeSpecifier[{NonNegativeIntegers} -> NonNegativeIntegers]]}, "equalityTransitivity"[
        InductiveRecursor[NonNegativeIntegers][Function[{Typed[m, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers], 0, Function[{Typed[d, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, If[Divisible[n, d + 1], s + f[d + 1], s]], m] == "TypeTheory.divisorTotal"[n, f, m]],
            "equalityReflexivity"[0],
            Function[{Typed[j, NonNegativeIntegers], Typed[ih, InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers], 0, Function[{Typed[d, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, If[Divisible[n, d + 1], s + f[d + 1], s]], j] == "TypeTheory.divisorTotal"[n, f, j]]}, "naturalDecision"["divisibleDecidable"[n, j + 1],
                InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers], 0, Function[{Typed[d, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, If[Divisible[n, d + 1], s + f[d + 1], s]], j] + f[j + 1], InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers], 0, Function[{Typed[d, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, If[Divisible[n, d + 1], s + f[d + 1], s]], j], "TypeTheory.divisorTotal"[n, f, j + 1],
                Function[{Typed[h, Divisible[n, j + 1]]}, "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, z + f[j + 1]], ih], "TypeTheory.divisorTotal_yes"[n, f, j, h]]],
                Function[{Typed[h, Not[Divisible[n, j + 1]]]}, "equalityTransitivity"[ih, "TypeTheory.divisorTotal_no"[n, f, j, h]]]]],
            n],
        "TypeTheory.divisorTotal_eq"[n, f]]]
];
prove["integerDivisorSumMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[f, TypeSpecifier[{NonNegativeIntegers} -> Integers]]}, "integerToLean"[DivisorSum[n, f]] == "TypeTheory.integerDivisorSumOf"[n, Function[{Typed[i, NonNegativeIntegers]}, "integerToLean"[f[i]]]]],
    Function[{Typed[n, NonNegativeIntegers], Typed[f, TypeSpecifier[{NonNegativeIntegers} -> Integers]]}, "equalityTransitivity"[
        InductiveRecursor[NonNegativeIntegers][Function[{Typed[m, NonNegativeIntegers]}, "integerToLean"[InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, Integers], "integerOfNatural"[0], Function[{Typed[d, NonNegativeIntegers], Typed[s, Integers]}, If[Divisible[n, d + 1], "integerAddition"[s, f[d + 1]], s]], m]] == "TypeTheory.integerDivisorTotal"[n, Function[{Typed[i, NonNegativeIntegers]}, "integerToLean"[f[i]]], m]],
            "integerToLeanOfNatural"[0],
            Function[{Typed[j, NonNegativeIntegers], Typed[ih, "integerToLean"[InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, Integers], "integerOfNatural"[0], Function[{Typed[d, NonNegativeIntegers], Typed[s, Integers]}, If[Divisible[n, d + 1], "integerAddition"[s, f[d + 1]], s]], j]] == "TypeTheory.integerDivisorTotal"[n, Function[{Typed[i, NonNegativeIntegers]}, "integerToLean"[f[i]]], j]]}, "decisionToLean"["divisibleDecidable"[n, j + 1],
                "integerAddition"[InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, Integers], "integerOfNatural"[0], Function[{Typed[d, NonNegativeIntegers], Typed[s, Integers]}, If[Divisible[n, d + 1], "integerAddition"[s, f[d + 1]], s]], j], f[j + 1]], InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, Integers], "integerOfNatural"[0], Function[{Typed[d, NonNegativeIntegers], Typed[s, Integers]}, If[Divisible[n, d + 1], "integerAddition"[s, f[d + 1]], s]], j], "TypeTheory.integerDivisorTotal"[n, Function[{Typed[i, NonNegativeIntegers]}, "integerToLean"[f[i]]], j + 1],
                Function[{Typed[h, Divisible[n, j + 1]]}, "equalityTransitivity"["integerToLeanAddition"[InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, Integers], "integerOfNatural"[0], Function[{Typed[d, NonNegativeIntegers], Typed[s, Integers]}, If[Divisible[n, d + 1], "integerAddition"[s, f[d + 1]], s]], j], f[j + 1]], "equalityTransitivity"[
                    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"[z, "integerToLean"[f[j + 1]]]], ih], "TypeTheory.integerDivisorTotal_yes"[n, Function[{Typed[i, NonNegativeIntegers]}, "integerToLean"[f[i]]], j, h]]]],
                Function[{Typed[h, Not[Divisible[n, j + 1]]]}, "equalityTransitivity"[ih, "TypeTheory.integerDivisorTotal_no"[n, Function[{Typed[i, NonNegativeIntegers]}, "integerToLean"[f[i]]], j, h]]]]],
            n],
        "TypeTheory.integerDivisorTotal_eq"[n, Function[{Typed[i, NonNegativeIntegers]}, "integerToLean"[f[i]]]]]]
];
prove["quotientRemainderMathlib", ForAll[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, QuotientRemainder[m, n] == "TypeTheory.quotientRemainder"[m, n]],
    Function[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, "TypeTheory.quotientRemainder_eq"[m, n]]
];

(* === integers, by their absolute value === *)
prove["integerDigitsMathlib", ForAll[{Typed[x, Integers]}, IntegerDigits[x] == "TypeTheory.digits"["Int.natAbs"["integerToLean"[x]], 10]],
    Function[{Typed[x, Integers]}, "equalityTransitivity"["digitsMathlib"["integerAbsoluteNatural"[x]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.digits"[z, 10]], "absoluteMathlib"[x]]]]
];
prove["integerDigitsInBaseMathlib", ForAll[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, IntegerDigits[x, b] == "TypeTheory.digits"["Int.natAbs"["integerToLean"[x]], b]],
    Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, "equalityTransitivity"["digitsInBaseMathlib"["integerAbsoluteNatural"[x], b, h], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.digits"[z, b]], "absoluteMathlib"[x]]]]
];
prove["integerDigitsPaddedMathlib", ForAll[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[l, NonNegativeIntegers], Typed[h, 2 <= b]}, IntegerDigits[x, b, l] == "TypeTheory.paddedDigits"["Int.natAbs"["integerToLean"[x]], b, l]],
    Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[l, NonNegativeIntegers], Typed[h, 2 <= b]}, "equalityTransitivity"["digitsPaddedMathlib"["integerAbsoluteNatural"[x], b, l, h], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.paddedDigits"[z, b, l]], "absoluteMathlib"[x]]]]
];
prove["integerDigitSumMathlib", ForAll[{Typed[x, Integers]}, DigitSum[x] == "TypeTheory.digitSum"["Int.natAbs"["integerToLean"[x]], 10]],
    Function[{Typed[x, Integers]}, "equalityTransitivity"["digitSumMathlib"["integerAbsoluteNatural"[x]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.digitSum"[z, 10]], "absoluteMathlib"[x]]]]
];
prove["integerDigitSumInBaseMathlib", ForAll[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, DigitSum[x, b] == "TypeTheory.digitSum"["Int.natAbs"["integerToLean"[x]], b]],
    Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, "equalityTransitivity"["digitSumInBaseMathlib"["integerAbsoluteNatural"[x], b, h], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.digitSum"[z, b]], "absoluteMathlib"[x]]]]
];
prove["integerDigitCountsMathlib", ForAll[{Typed[x, Integers]}, DigitCount[x] == "TypeTheory.digitCounts"["Int.natAbs"["integerToLean"[x]], 10]],
    Function[{Typed[x, Integers]}, "equalityTransitivity"["digitCountsMathlib"["integerAbsoluteNatural"[x]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.digitCounts"[z, 10]], "absoluteMathlib"[x]]]]
];
prove["integerDigitCountsInBaseMathlib", ForAll[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, DigitCount[x, b] == "TypeTheory.digitCounts"["Int.natAbs"["integerToLean"[x]], b]],
    Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, "equalityTransitivity"["digitCountsInBaseMathlib"["integerAbsoluteNatural"[x], b, h], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.digitCounts"[z, b]], "absoluteMathlib"[x]]]]
];
prove["integerDigitCountMathlib", ForAll[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[d, NonNegativeIntegers], Typed[h, 2 <= b]}, DigitCount[x, b, d] == "TypeTheory.digitCount"["Int.natAbs"["integerToLean"[x]], b, d]],
    Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[d, NonNegativeIntegers], Typed[h, 2 <= b]}, "equalityTransitivity"["digitCountMathlib"["integerAbsoluteNatural"[x], b, d, h], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.digitCount"[z, b, d]], "absoluteMathlib"[x]]]]
];
prove["integerDigitMathlib", ForAll[{Typed[x, Integers], Typed[k, NonNegativeIntegers]}, NumberDigit[x, k] == "TypeTheory.digit"["Int.natAbs"["integerToLean"[x]], k, 10]],
    Function[{Typed[x, Integers], Typed[k, NonNegativeIntegers]}, "equalityTransitivity"["digitMathlib"["integerAbsoluteNatural"[x], k], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.digit"[z, k, 10]], "absoluteMathlib"[x]]]]
];
prove["integerDigitInBaseMathlib", ForAll[{Typed[x, Integers], Typed[k, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, NumberDigit[x, k, b] == "TypeTheory.digit"["Int.natAbs"["integerToLean"[x]], k, b]],
    Function[{Typed[x, Integers], Typed[k, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, "equalityTransitivity"["digitInBaseMathlib"["integerAbsoluteNatural"[x], k, b, h], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.digit"[z, k, b]], "absoluteMathlib"[x]]]]
];
prove["integerReverseMathlib", ForAll[{Typed[x, Integers]}, IntegerReverse[x] == "TypeTheory.reverseDigits"["Int.natAbs"["integerToLean"[x]], 10]],
    Function[{Typed[x, Integers]}, "equalityTransitivity"["reverseMathlib"["integerAbsoluteNatural"[x]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.reverseDigits"[z, 10]], "absoluteMathlib"[x]]]]
];
prove["integerReverseInBaseMathlib", ForAll[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, IntegerReverse[x, b] == "TypeTheory.reverseDigits"["Int.natAbs"["integerToLean"[x]], b]],
    Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, "equalityTransitivity"["reverseInBaseMathlib"["integerAbsoluteNatural"[x], b, h], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.reverseDigits"[z, b]], "absoluteMathlib"[x]]]]
];
prove["integerReversePaddedMathlib", ForAll[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[l, NonNegativeIntegers], Typed[h, 2 <= b]}, IntegerReverse[x, b, l] == "TypeTheory.reversePadded"["Int.natAbs"["integerToLean"[x]], b, l]],
    Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[l, NonNegativeIntegers], Typed[h, 2 <= b]}, "equalityTransitivity"["reversePaddedMathlib"["integerAbsoluteNatural"[x], b, l, h], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.reversePadded"[z, b, l]], "absoluteMathlib"[x]]]]
];
prove["integerThueMorseMathlib", ForAll[{Typed[x, Integers]}, ThueMorse[x] == "TypeTheory.thueMorse"["Int.natAbs"["integerToLean"[x]]]],
    Function[{Typed[x, Integers]}, "equalityTransitivity"["thueMorseMathlib"["integerAbsoluteNatural"[x]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.thueMorse"[z]], "absoluteMathlib"[x]]]]
];
prove["integerDivisorsMathlib", ForAll[{Typed[x, Integers]}, Divisors[x] == "TypeTheory.divisors"["Int.natAbs"["integerToLean"[x]]]],
    Function[{Typed[x, Integers]}, "equalityTransitivity"["divisorsMathlib"["integerAbsoluteNatural"[x]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.divisors"[z]], "absoluteMathlib"[x]]]]
];
