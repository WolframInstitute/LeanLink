(* wolframscript -f Aliquot.wls slice.wxf : PureMath's AliquotSum, AbundantQ, DeficientQ and AmicableNumberQ, as TypeTheory
   reads their definitions, are the sum of Mathlib's Nat.properDivisors, Nat.Abundant, Nat.Deficient and, for amicable
   numbers, which Mathlib does not have, their definition by that sum: for every positive n. The slice has the theorems of
   Aliquot.lean and those of ../NumberTheory/NaturalFunctions.lean. PUREMATH_DIR names PureMath's paclet folder, at
   e1b59ab17. *)
research = ParentDirectory[DirectoryName[$InputFileName]];
Get[FileNameJoin[{research, "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
store = importStore[Last[$ScriptCommandLine]];
native["NumberTheory/NaturalFunctions.wl"];
Get[FileNameJoin[{research, "PureMathBridge", "Abundance.wl"}]];
store = readStore[store, TypeTheoryFormalize[AmicableNumberQ, store]];

With[{positive = Unevaluated[Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]], s = "PureMath.properDivisorSum"},
(* the reading gives AliquotSum the positive number that is the predecessor of m and 1 more: m itself, as m is positive *)
prove["aliquotRebuilt",
    ForAll[{Typed[m, NonNegativeIntegers]}, Implies[m > 0,
        Subtract[DivisorSigma[1, NaturalNumberPredecessor[m] + 1], NaturalNumberPredecessor[m] + 1] == s[m]]],
    Function[{Typed[m, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[j, NonNegativeIntegers]}, Implies[j > 0, Subtract[DivisorSigma[1, NaturalNumberPredecessor[j] + 1], NaturalNumberPredecessor[j] + 1] == s[j]]],
        Function[{Typed[h, 0 > 0]}, InductiveRecursor[False][
            Function[{Typed[f, False]}, Subtract[DivisorSigma[1, NaturalNumberPredecessor[0] + 1], NaturalNumberPredecessor[0] + 1] == s[0]], "successorNotLessEqualZero"[0, h]]],
        Function[{Typed[k, NonNegativeIntegers], Typed[ih, Implies[k > 0, Subtract[DivisorSigma[1, NaturalNumberPredecessor[k] + 1], NaturalNumberPredecessor[k] + 1] == s[k]]], Typed[h, k + 1 > 0]}, "aliquotToLean"[k + 1]],
        m
    ]]
];
(* the condition on the sum m of a number n, as read and in Lean *)
prove["amicableAt",
    ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Equivalent[
        m != n && (m > 0 && Subtract[DivisorSigma[1, NaturalNumberPredecessor[m] + 1], NaturalNumberPredecessor[m] + 1] == n),
        m != n && ("Nat.lt"[0, m] && s[m] == n)]],
    Function[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, "equivalentIntroduction"[
        "conjunctionCongruence"[Function[{Typed[h, m != n]}, h],
            Function[{Typed[h, m > 0 && Subtract[DivisorSigma[1, NaturalNumberPredecessor[m] + 1], NaturalNumberPredecessor[m] + 1] == n]}, InductiveRecursor[And][
                Function[{Typed[w, m > 0 && Subtract[DivisorSigma[1, NaturalNumberPredecessor[m] + 1], NaturalNumberPredecessor[m] + 1] == n]}, "Nat.lt"[0, m] && s[m] == n],
                Function[{Typed[l, m > 0], Typed[e, Subtract[DivisorSigma[1, NaturalNumberPredecessor[m] + 1], NaturalNumberPredecessor[m] + 1] == n]},
                    "andIntroduction"["forward"["lessThanToLean"[0, m], l], "equalityTransitivity"["equalitySymmetry"["aliquotRebuilt"[m, l]], e]]], h]]],
        "conjunctionCongruence"[Function[{Typed[h, m != n]}, h],
            Function[{Typed[h, "Nat.lt"[0, m] && s[m] == n]}, InductiveRecursor[And][
                Function[{Typed[w, "Nat.lt"[0, m] && s[m] == n]}, m > 0 && Subtract[DivisorSigma[1, NaturalNumberPredecessor[m] + 1], NaturalNumberPredecessor[m] + 1] == n],
                Function[{Typed[l, "Nat.lt"[0, m]], Typed[e, s[m] == n]},
                    "andIntroduction"["backward"["lessThanToLean"[0, m], l], "equalityTransitivity"["aliquotRebuilt"[m, "backward"["lessThanToLean"[0, m], l]], e]]], h]]]
    ]]
];
prove["amicableMathlib", ForAll[{Typed[n, positive]}, Equivalent[AmicableNumberQ[n], "PureMath.Amicable"[n[["element"]]]]],
    Function[{Typed[n, positive]}, Construct["equalitySubstitution", NonNegativeIntegers,
        Function[{Typed[z, NonNegativeIntegers]}, Equivalent[AmicableNumberQ[n], z != n[["element"]] && ("Nat.lt"[0, z] && s[z] == n[["element"]])]],
        AliquotSum[n], s[n[["element"]]], "aliquotSumMathlib"[n], "amicableAt"[n[["element"]], AliquotSum[n]]]]
];
(* 6 is the sum of its own proper divisors: without m != n it would count as amicable *)
prove["sixNotAmicable", ForAll[{Typed[h, 6 > 0]}, Not[AmicableNumberQ[Construct["subtype", NonNegativeIntegers, Function[{Typed[i, NonNegativeIntegers]}, i > 0], 6, h]]]],
    Function[{Typed[h, 6 > 0], Typed[g, AmicableNumberQ[Construct["subtype", NonNegativeIntegers, Function[{Typed[i, NonNegativeIntegers]}, i > 0], 6, h]]]}, InductiveRecursor[And][
        Function[{Typed[w, AmicableNumberQ[Construct["subtype", NonNegativeIntegers, Function[{Typed[i, NonNegativeIntegers]}, i > 0], 6, h]]]}, False],
        Function[{Typed[d, 6 != 6], Typed[r, 6 > 0 && Subtract[DivisorSigma[1, 6], 6] == 6]}, d["equalityReflexivity"[6]]], g]]
];
prove["sixWithoutTheCondition", Subtract[DivisorSigma[1, 6], 6] > 0 && Subtract[DivisorSigma[1, Subtract[DivisorSigma[1, 6], 6]], Subtract[DivisorSigma[1, 6], 6]] == 6,
    "andIntroduction"["lessEqualSuccessor"["lessEqualZero"[5]], "equalityReflexivity"[6]]
];
refuse["amicableWithoutDistinct", ForAll[{Typed[n, positive]}, Equivalent[AmicableNumberQ[n], "Nat.lt"[0, s[n[["element"]]]] && s[s[n[["element"]]]] == n[["element"]]]], "amicableMathlib"];
refuse["abundantFalse", ForAll[{Typed[n, positive]}, Equivalent[AbundantQ[n], "Nat.Deficient"[n[["element"]]]]], "abundantMathlib"];
refuse["aliquotFalse", ForAll[{Typed[n, positive]}, AliquotSum[n] == "TypeTheory.sigma"[1, n[["element"]]]], "aliquotSumMathlib"]
];
finish[]
