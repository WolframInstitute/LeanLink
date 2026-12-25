(* wolframscript -f MultisetCoefficient.wls slice.wxf : PureMath's MultisetCoefficient, as TypeTheory reads its definition,
   proved equal to Mathlib's Nat.multichoose in one store, compared in the integers, where the source computes, for all
   n and k and so at (0, 0), where it is Binomial[-1, 0]. The slice has the cone of Nat.multichoose_eq, with its proofs.
   The environment variables and the dictionary are SharedStore.wls's. *)
Get[FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName]], "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
mathlib = importStore[Last[$ScriptCommandLine]];

store = readStore[mathlib, TypeTheoryFormalize[MultisetCoefficient, base]];
native["NumberTheory/NaturalFunctions.wl", {"binomialMathlib"}];
prove["successorDifference",
    ForAll[{Typed[p, NonNegativeIntegers]}, "integerSubtraction"["integerOfNatural"[p + 1], "integerOfNatural"[1]] == "integerOfNatural"[p]],
    Function[{Typed[p, NonNegativeIntegers]}, "equalityTransitivity"[
        "equalityCongruence"[Function[{Typed[m, NonNegativeIntegers]}, "integerSubtraction"["integerOfNatural"[m], "integerOfNatural"[1]]], "additionCommutativity"[p, 1]],
        "integerLiteralDifferenceNonnegative"[1, p]
    ]]
];
prove["zeroSubtract",
    ForAll[{Typed[p, NonNegativeIntegers]}, Subtract[0, p] == 0],
    Function[{Typed[p, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, Subtract[0, i] == 0], "equalityReflexivity"[0],
        Function[{Typed[j, NonNegativeIntegers], Typed[h, Subtract[0, j] == 0]}, "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, NaturalNumberPredecessor[x]], h]], p
    ]]
];
prove["absoluteNatural",
    ForAll[{Typed[p, NonNegativeIntegers]}, "integerAbsoluteNatural"["integerOfNatural"[p]] == p],
    Function[{Typed[p, NonNegativeIntegers]}, "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, p + x], "zeroSubtract"[p]]]
];
(* the signs compute, and the absolute values are p and k *)
prove["integerBinomialNatural",
    ForAll[{Typed[p, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Binomial["integerOfNatural"[p], "integerOfNatural"[k]] == "integerOfNatural"[Binomial[p, k]]],
    Function[{Typed[p, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, "equalityTransitivity"[
        "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, "integerOfNatural"[Binomial[x, "integerAbsoluteNatural"["integerOfNatural"[k]]]]], "absoluteNatural"[p]],
        "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, "integerOfNatural"[Binomial[p, x]]], "absoluteNatural"[k]]
    ]]
];
prove["partLessEqual",
    ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, k <= n + k],
    Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, i <= n + i], "lessEqualZero"[n],
        Function[{Typed[j, NonNegativeIntegers], Typed[h, j <= n + j]}, "lessEqualSuccessor"[h]], k
    ]]
];
(* s is n + k: at 0 only k = 0 is left, and Binomial[-1, 0] is 1 *)
prove["shiftedBinomial",
    ForAll[{Typed[s, NonNegativeIntegers], Typed[k, NonNegativeIntegers], Typed[h, k <= s]},
        Binomial["integerSubtraction"["integerOfNatural"[s], "integerOfNatural"[1]], "integerOfNatural"[k]] == "integerOfNatural"["Nat.choose"[Subtract[s, 1], k]]],
    Function[{Typed[s, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, ForAll[{Typed[k, NonNegativeIntegers], Typed[h, k <= i]},
            Binomial["integerSubtraction"["integerOfNatural"[i], "integerOfNatural"[1]], "integerOfNatural"[k]] == "integerOfNatural"["Nat.choose"[Subtract[i, 1], k]]]],
        Function[{Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
            Function[{Typed[i, NonNegativeIntegers]}, ForAll[{Typed[h, i <= 0]},
                Binomial["integerSubtraction"["integerOfNatural"[0], "integerOfNatural"[1]], "integerOfNatural"[i]] == "integerOfNatural"["Nat.choose"[Subtract[0, 1], i]]]],
            Function[{Typed[h, 0 <= 0]}, "equalityReflexivity"["integerOfNatural"[1]]],
            Function[{Typed[j, NonNegativeIntegers], Typed[ih, ForAll[{Typed[h, j <= 0]},
                Binomial["integerSubtraction"["integerOfNatural"[0], "integerOfNatural"[1]], "integerOfNatural"[j]] == "integerOfNatural"["Nat.choose"[Subtract[0, 1], j]]]], Typed[h, j + 1 <= 0]},
                InductiveRecursor[False][Function[{Typed[f, False]}, Binomial["integerSubtraction"["integerOfNatural"[0], "integerOfNatural"[1]], "integerOfNatural"[j + 1]] == "integerOfNatural"["Nat.choose"[Subtract[0, 1], j + 1]]], "successorNotLessEqualZero"[j, h]]],
            k
        ]],
        Function[{Typed[p, NonNegativeIntegers], Typed[ih, ForAll[{Typed[k, NonNegativeIntegers], Typed[h, k <= p]},
            Binomial["integerSubtraction"["integerOfNatural"[p], "integerOfNatural"[1]], "integerOfNatural"[k]] == "integerOfNatural"["Nat.choose"[Subtract[p, 1], k]]]], Typed[k, NonNegativeIntegers], Typed[h, k <= p + 1]},
            "equalityTransitivity"[
                "equalityCongruence"[Function[{Typed[x, Integers]}, Binomial[x, "integerOfNatural"[k]]], "successorDifference"[p]],
                "equalityTransitivity"["integerBinomialNatural"[p, k], "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, "integerOfNatural"[x]], "binomialMathlib"[p, k]]]
            ]],
        s
    ]]
];
prove["multisetCoefficientMathlib",
    ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, MultisetCoefficient[n, k] == "integerOfNatural"["Nat.multichoose"[n, k]]],
    Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, "equalityTransitivity"[
        "shiftedBinomial"[n + k, k, "partLessEqual"[n, k]],
        "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, "integerOfNatural"[x]], "equalitySymmetry"["Nat.multichoose_eq"[n, k]]]
    ]]
];
prove["multisetCoefficientZero", MultisetCoefficient[0, 0] == "integerOfNatural"[1], "equalityReflexivity"["integerOfNatural"[1]]];
refuse["multisetCoefficientFalse",
    ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, MultisetCoefficient[n, k] == "integerOfNatural"["Nat.multichoose"[k, n]]],
    Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, "equalityTransitivity"[
        "shiftedBinomial"[n + k, k, "partLessEqual"[n, k]],
        "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, "integerOfNatural"[x]], "equalitySymmetry"["Nat.multichoose_eq"[n, k]]]
    ]]
];
refuse["multisetCoefficientZeroFalse", MultisetCoefficient[0, 0] == "integerOfNatural"[0], "equalityReflexivity"["integerOfNatural"[1]]];
finish[]
