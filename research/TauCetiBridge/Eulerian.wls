(* wolframscript -f Eulerian.wls slice.wxf : PureMath's EulerianNumber[n, k], for k < n, is the coefficient of X^k in the Eulerian
   polynomial of n of Tau Ceti (v4.36.0, commit d91980bdc2), TauCeti.eulerianPolynomial, defined by its differential
   recurrence. PureMathBridge/Counts.wls proves EulerianNumber the alternating sum PureMath's Lean files define;
   PureMath.eulerian_eq_tauCeti, in EulerianTauCeti.lean there, proves that sum the coefficient, for all n and k. Then the
   recurrence of the numbers in TypeTheory's own integers. Nothing is said of permutations. The slice has the theorems
   Eulerian.roots.txt names. PUREMATH_DIR names PureMath's paclet folder, at e1b59ab17. *)
research = ParentDirectory[DirectoryName[$InputFileName]];
Get[FileNameJoin[{research, "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
store = importStore[Last[$ScriptCommandLine]];
after["PureMathBridge/Counts.wls"];

With[{
    positive = Unevaluated[Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]],
    next = Unevaluated["subtype"[n[["element"]] + 1, "lessEqualSuccessor"["lessEqualZero"[n[["element"]]]]]],
    row = Unevaluated[n[["element"]]]
},
prove["eulerianTauCeti",
    ForAll[{Typed[n, positive], Typed[k, NonNegativeIntegers], Typed[h, k < row]}, "integerToLean"[EulerianNumber[n, k]] == "PureMath.eulerianCoefficient"[row, k]],
    Function[{Typed[n, positive], Typed[k, NonNegativeIntegers], Typed[h, k < row]}, "equalityTransitivity"["eulerianMathlib"[n, k, h], "PureMath.eulerian_eq_tauCeti"[row, k]]]
];
refuse["eulerianTauCetiShifted",
    ForAll[{Typed[n, positive], Typed[k, NonNegativeIntegers], Typed[h, k < row]}, "integerToLean"[EulerianNumber[n, k]] == "PureMath.eulerianCoefficient"[row, k + 1]], "eulerianTauCeti"];

(* E(n + 1, k + 1) = (k + 2) E(n, k + 1) + (n - k) E(n, k) *)
With[{
    first = Unevaluated["integerMultiplication"["integerOfNatural"[k + 2], EulerianNumber[n, k + 1]]],
    second = Unevaluated["integerMultiplication"["integerSubtraction"["integerOfNatural"[n[["element"]]], "integerOfNatural"[k]], EulerianNumber[n, k]]],
    below = Unevaluated["lessEqualFromLean"[k + 1, n[["element"]], "PureMath.column_lower"[n[["element"]], k, "lessEqualToLean"[k + 2, n[["element"]], h]]]]
},
proveChain["eulerianFirstToLean",
    ForAll[{Typed[n, positive], Typed[k, NonNegativeIntegers], Typed[h, k + 1 < row]}, "integerToLean"[first] == "Int.mul"["Int.ofNat"[k + 2], "PureMath.eulerian"[row, k + 1]]],
    {Typed[n, positive], Typed[k, NonNegativeIntegers], Typed[h, k + 1 < row]},
    "integerToLeanMultiplication"["integerOfNatural"[k + 2], EulerianNumber[n, k + 1]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"[z, "integerToLean"[EulerianNumber[n, k + 1]]]], "integerToLeanOfNatural"[k + 2]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"["Int.ofNat"[k + 2], z]], "eulerianMathlib"[n, k + 1, h]]
];
proveChain["eulerianSecondToLean",
    ForAll[{Typed[n, positive], Typed[k, NonNegativeIntegers], Typed[h, k < row]}, "integerToLean"[second] == "Int.mul"["Int.sub"["Int.ofNat"[row], "Int.ofNat"[k]], "PureMath.eulerian"[row, k]]],
    {Typed[n, positive], Typed[k, NonNegativeIntegers], Typed[h, k < row]},
    "integerToLeanMultiplication"["integerSubtraction"["integerOfNatural"[row], "integerOfNatural"[k]], EulerianNumber[n, k]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"[z, "integerToLean"[EulerianNumber[n, k]]]], "integerToLeanSubtraction"["integerOfNatural"[row], "integerOfNatural"[k]]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"["Int.sub"[z, "integerToLean"["integerOfNatural"[k]]], "integerToLean"[EulerianNumber[n, k]]]], "integerToLeanOfNatural"[row]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"["Int.sub"["Int.ofNat"[row], z], "integerToLean"[EulerianNumber[n, k]]]], "integerToLeanOfNatural"[k]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"["Int.sub"["Int.ofNat"[row], "Int.ofNat"[k]], z]], "eulerianMathlib"[n, k, h]]
];
proveChain["eulerianSumToLean",
    ForAll[{Typed[n, positive], Typed[k, NonNegativeIntegers], Typed[h, k + 1 < row]},
        "integerToLean"["integerAddition"[first, second]] == "Int.add"["Int.mul"["Int.ofNat"[k + 2], "PureMath.eulerian"[row, k + 1]], "Int.mul"["Int.sub"["Int.ofNat"[row], "Int.ofNat"[k]], "PureMath.eulerian"[row, k]]]],
    {Typed[n, positive], Typed[k, NonNegativeIntegers], Typed[h, k + 1 < row]},
    "integerToLeanAddition"[first, second],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"[z, "integerToLean"[second]]], "eulerianFirstToLean"[n, k, h]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"["Int.mul"["Int.ofNat"[k + 2], "PureMath.eulerian"[row, k + 1]], z]], "eulerianSecondToLean"[n, k, below]]
];
prove["eulerianRecurrence",
    ForAll[{Typed[n, positive], Typed[k, NonNegativeIntegers], Typed[h, k + 1 < row]},
        EulerianNumber[next, k + 1] == "integerAddition"[first, second]],
    Function[{Typed[n, positive], Typed[k, NonNegativeIntegers], Typed[h, k + 1 < row]},
        "integerToLeanInjective"[EulerianNumber[next, k + 1], "integerAddition"[first, second],
            "equalityTransitivity"["eulerianMathlib"[next, k + 1, "lessEqualSuccessor"[below]], "equalityTransitivity"["PureMath.eulerian_recurrence"[row, k], "equalitySymmetry"["eulerianSumToLean"[n, k, h]]]]]]
]
]
];
finish[]
