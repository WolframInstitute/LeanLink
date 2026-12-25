(* IntegerLength, IntegerDigits and DigitSum of natural numbers in a base of 2 or more, for the number theory and for
   PureMath's DigitalRoot and others. Needs OrderConversion.wl and Decisions.wl in store. *)
prove["integerLengthMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, IntegerLength[n, b] == "TypeTheory.digitsLength"[n, b]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, "TypeTheory.integerLength_eq"[n, b, "lessEqualToLean"[2, b, h]]]
];
prove["twoLessTwo", 2 <= 2, "lessEqualFromLean"[2, 2, "TypeTheory.two_le_two"]];
prove["twoLessTen", 2 <= 10, "lessEqualFromLean"[2, 10, "TypeTheory.two_le_ten"]];
prove["digitsInBaseMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, IntegerDigits[n, b] == "TypeTheory.digits"[n, b]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, "listDecision"["naturalNumberEqualityDecidable"[n, 0], "Prepend"[0, "{}"], "digitsFrom"[IntegerLength[n, b], b, n, "{}"], "TypeTheory.digits"[n, b],
        "TypeTheory.digits_zero"[n, b], "TypeTheory.digits_positive"[n, b, "lessEqualToLean"[2, b, h]]]]
];
prove["digitSumInBaseMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, DigitSum[n, b] == "TypeTheory.digitSum"[n, b]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, {NonNegativeIntegers}]}, "naturalListTotal"[z]], "digitsInBaseMathlib"[n, b, h]], "TypeTheory.digitSum_eq"[n, b]]]
];
