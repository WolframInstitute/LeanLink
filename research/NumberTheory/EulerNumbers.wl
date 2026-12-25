(* EulerE: the coefficients of 2 / (exp X + exp (-X)), from Entringer's triangle. Needs PrimitiveRoots.wl in store. *)
prove["nextRowToLean", ForAll[{Typed[l, {NonNegativeIntegers}]}, "prefixSums"[Reverse[l]] == "TypeTheory.partialSums"["TypeTheory.turned"[l], 0]],
    Function[{Typed[l, {NonNegativeIntegers}]}, "equalityReflexivity"["prefixSums"[Reverse[l]]]]
];
prove["entringerRowToLean", ForAll[{Typed[n, NonNegativeIntegers]}, "entringerRow"[n] == "TypeTheory.entringerRow"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][Function[{Typed[at, NonNegativeIntegers]}, "entringerRow"[at] == "TypeTheory.entringerRow"[at]],
        "equalityReflexivity"["entringerRow"[0]],
        Function[{Typed[j, NonNegativeIntegers], Typed[ih, "entringerRow"[j] == "TypeTheory.entringerRow"[j]]}, "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, {NonNegativeIntegers}]}, "prefixSums"[Reverse[z]]], ih], "nextRowToLean"["TypeTheory.entringerRow"[j]]]],
        n]]
];
prove["zigzagToLean", ForAll[{Typed[n, NonNegativeIntegers]}, If[n == 0, 1, "naturalListTotal"["entringerRow"[Subtract[n, 1]]]] == "TypeTheory.zigzag"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, "naturalDecision"["naturalNumberEqualityDecidable"[n, 0], 1, "naturalListTotal"["entringerRow"[Subtract[n, 1]]], "TypeTheory.zigzag"[n], "TypeTheory.zigzag_zero"[n],
        Function[{Typed[h, Not[n == 0]]}, "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, {NonNegativeIntegers}]}, "naturalListTotal"[z]], "entringerRowToLean"[Subtract[n, 1]]], "TypeTheory.zigzag_positive"[n, h]]]]]
];
prove["eulerMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, "integerToLean"[EulerE[n]] == "TypeTheory.eulerInteger"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, "decisionToLean"["naturalNumberEqualityDecidable"[Mod[n, 2], 1], "integerOfNatural"[0], If[Mod[n, 4] == 0, "integerOfNatural"[If[n == 0, 1, "naturalListTotal"["entringerRow"[Subtract[n, 1]]]]], "integerNegation"["integerOfNatural"[If[n == 0, 1, "naturalListTotal"["entringerRow"[Subtract[n, 1]]]]]]], "TypeTheory.eulerInteger"[n],
        Function[{Typed[h, Mod[n, 2] == 1]}, "equalityTransitivity"["integerToLeanOfNatural"[0], "TypeTheory.euler_odd"[n, h]]],
        Function[{Typed[h, Not[Mod[n, 2] == 1]]}, "decisionToLean"["naturalNumberEqualityDecidable"[Mod[n, 4], 0], "integerOfNatural"[If[n == 0, 1, "naturalListTotal"["entringerRow"[Subtract[n, 1]]]]], "integerNegation"["integerOfNatural"[If[n == 0, 1, "naturalListTotal"["entringerRow"[Subtract[n, 1]]]]]], "TypeTheory.eulerInteger"[n],
            Function[{Typed[g, Mod[n, 4] == 0]}, "equalityTransitivity"["positiveValueToLean"[If[n == 0, 1, "naturalListTotal"["entringerRow"[Subtract[n, 1]]]], "TypeTheory.zigzag"[n], "zigzagToLean"[n]], "TypeTheory.euler_plus"[n, h, g]]],
            Function[{Typed[g, Not[Mod[n, 4] == 0]]}, "equalityTransitivity"["integerToLeanNegation"["integerOfNatural"[If[n == 0, 1, "naturalListTotal"["entringerRow"[Subtract[n, 1]]]]]], "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.neg"[z]], "positiveValueToLean"[If[n == 0, 1, "naturalListTotal"["entringerRow"[Subtract[n, 1]]]], "TypeTheory.zigzag"[n], "zigzagToLean"[n]]], "TypeTheory.euler_minus"[n, h, g]]]]]]]]
];
prove["eulerNumberMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, "Rat.ofInt"["integerToLean"[EulerE[n]]] == "TypeTheory.eulerNumber"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "Rat.ofInt"[z]], "eulerMathlib"[n]], "TypeTheory.eulerInteger_number"[n]]]
];
