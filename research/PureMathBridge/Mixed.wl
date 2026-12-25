(* statements about functions of several scripts, which one store can have after ComposeStores.wls put the scripts' stores together:
   the name of each says which. They follow from the scripts' theorems alone. *)
With[{positive = Unevaluated[Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]], base = Unevaluated[Subtype[Function[{Typed[i, NonNegativeIntegers]}, i >= 2]]]},
(* one function of another's value: Sums and Aliquot *)
prove["primorialOfAliquotSum", ForAll[{Typed[n, positive]}, Primorial[AliquotSum[n]] == "primorial"["PureMath.properDivisorSum"[n[["element"]]]]],
    Function[{Typed[n, positive]}, "equalityTransitivity"["primorialMathlib"[AliquotSum[n]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "primorial"[z]], "aliquotSumMathlib"[n]]]]
];
refuse["primorialOfAliquotSumOneMore", ForAll[{Typed[n, positive]}, Primorial[AliquotSum[n]] == "primorial"["PureMath.properDivisorSum"[n[["element"]] + 1]]],
    Function[{Typed[n, positive]}, "equalityTransitivity"["primorialMathlib"[AliquotSum[n]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "primorial"[z]], "aliquotSumMathlib"[n]]]]
];
(* Factors, Counts and the native EulerPhi *)
prove["radicalAndMotzkinOfEulerPhi", ForAll[{Typed[n, positive]}, RadicalInteger[n] + MotzkinNumber[EulerPhi[n[["element"]]]] == "PureMath.radical"[n[["element"]]] + "PureMath.motzkin"["Nat.totient"[n[["element"]]]]],
    Function[{Typed[n, positive]}, "equalityTransitivity"[
        "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, z + MotzkinNumber[EulerPhi[n[["element"]]]]], "radicalIntegerMathlib"[n]],
        "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "PureMath.radical"[n[["element"]]] + z],
            "equalityTransitivity"["motzkinMathlib"[EulerPhi[n[["element"]]]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "PureMath.motzkin"[z]], "eulerPhiMathlib"[n[["element"]]]]]]
    ]]
];
(* Predicates and Digits *)
prove["happyAndDigitalRoot", ForAll[{Typed[n, positive], Typed[b, base], Typed[h, HappyNumberQ[n, b]]}, "PureMath.Happy"[n[["element"]], b[["element"]]] && DigitalRoot[n[["element"]], b] == "PureMath.digitalRoot"[n[["element"]], b[["element"]]]],
    Function[{Typed[n, positive], Typed[b, base], Typed[h, HappyNumberQ[n, b]]}, "andIntroduction"["forward"["happyNumberMathlib"[n, b], h], "digitalRootInBaseMathlib"[n[["element"]], b]]]
]
];
