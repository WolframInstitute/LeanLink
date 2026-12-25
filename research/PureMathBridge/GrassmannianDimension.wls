(* wolframscript -f GrassmannianDimension.wls slice.wxf : PureMath's GrassmannianDimension, as TypeTheory reads its
   definition, for k <= n. The reading drops the guard, so the theorems state it. The signed formula holds without it; the
   formula in natural numbers does not, which is checked at (3, 2). A slice with the theorem on matrices gives their
   dimension too: a count of parameters, not a theorem on the Grassmannian. PUREMATH_DIR names PureMath's paclet folder,
   at e1b59ab17. *)
research = ParentDirectory[DirectoryName[$InputFileName]];
Get[FileNameJoin[{research, "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
store = importStore[Last[$ScriptCommandLine]];
native["IntegerConversion/IntegerConversion.wl"];
native["IntegerConversion/OrderConversion.wl"];
store = readStore[store, TypeTheoryFormalize[GrassmannianDimension, base]];

prove["grassmannianDimensionSigned",
    ForAll[{Typed[k, NonNegativeIntegers], Typed[n, Integers], Typed[h, "integerLessEqual"["integerOfNatural"[k], n]]},
        "integerToLean"[GrassmannianDimension[k, n]] == "Int.mul"["Int.ofNat"[k], "Int.sub"["integerToLean"[n], "Int.ofNat"[k]]]],
    Function[{Typed[k, NonNegativeIntegers], Typed[n, Integers], Typed[h, "integerLessEqual"["integerOfNatural"[k], n]]}, "equalityTransitivity"[
        "integerToLeanMultiplication"["integerOfNatural"[k], "integerSubtraction"[n, "integerOfNatural"[k]]],
        "equalityTransitivity"[
            "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"[z, "integerToLean"["integerSubtraction"[n, "integerOfNatural"[k]]]]], "integerToLeanOfNatural"[k]],
            "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"["Int.ofNat"[k], z]], "equalityTransitivity"[
                "integerToLeanSubtraction"[n, "integerOfNatural"[k]],
                "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.sub"["integerToLean"[n], z]], "integerToLeanOfNatural"[k]]]]
        ]
    ]]
];
(* the same at a natural n without the guard, for the next two *)
prove["signedAtNatural",
    ForAll[{Typed[k, NonNegativeIntegers], Typed[n, NonNegativeIntegers]},
        "integerToLean"[GrassmannianDimension[k, "integerOfNatural"[n]]] == "Int.mul"["Int.ofNat"[k], "Int.sub"["Int.ofNat"[n], "Int.ofNat"[k]]]],
    Function[{Typed[k, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, "equalityTransitivity"[
        "integerToLeanMultiplication"["integerOfNatural"[k], "integerSubtraction"["integerOfNatural"[n], "integerOfNatural"[k]]],
        "equalityTransitivity"[
            "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"[z, "integerToLean"["integerSubtraction"["integerOfNatural"[n], "integerOfNatural"[k]]]]], "integerToLeanOfNatural"[k]],
            "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"["Int.ofNat"[k], z]], "equalityTransitivity"[
                "integerToLeanSubtraction"["integerOfNatural"[n], "integerOfNatural"[k]],
                "equalityTransitivity"[
                    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.sub"[z, "integerToLean"["integerOfNatural"[k]]]], "integerToLeanOfNatural"[n]],
                    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.sub"["Int.ofNat"[n], z]], "integerToLeanOfNatural"[k]]]]]
        ]
    ]]
];
prove["grassmannianDimensionMathlib",
    ForAll[{Typed[k, NonNegativeIntegers], Typed[n, NonNegativeIntegers], Typed[h, k <= n]},
        "integerToLean"[GrassmannianDimension[k, "integerOfNatural"[n]]] == "Int.ofNat"[k Subtract[n, k]]],
    Function[{Typed[k, NonNegativeIntegers], Typed[n, NonNegativeIntegers], Typed[h, k <= n]},
        "equalityTransitivity"["signedAtNatural"[k, n], "PureMath.GrassmannianDimension.cast"[k, n, "lessEqualToLean"[k, n, h]]]]
];
(* the guard is needed: at (3, 2) the same equation is false *)
prove["grassmannianDimensionGuard",
    Not["integerToLean"[GrassmannianDimension[3, "integerOfNatural"[2]]] == "Int.ofNat"[3 Subtract[2, 3]]],
    Function[{Typed[h, "integerToLean"[GrassmannianDimension[3, "integerOfNatural"[2]]] == "Int.ofNat"[3 Subtract[2, 3]]]},
        "PureMath.GrassmannianDimension.guard"["equalityTransitivity"["equalitySymmetry"["signedAtNatural"[3, 2]], h]]]
];
refuse["withoutGuard",
    ForAll[{Typed[k, NonNegativeIntegers], Typed[n, NonNegativeIntegers]},
        "integerToLean"[GrassmannianDimension[k, "integerOfNatural"[n]]] == "Int.ofNat"[k Subtract[n, k]]], "grassmannianDimensionMathlib"];
refuse["sumFalse",
    ForAll[{Typed[k, NonNegativeIntegers], Typed[n, NonNegativeIntegers], Typed[h, k <= n]},
        "integerToLean"[GrassmannianDimension[k, "integerOfNatural"[n]]] == "Int.ofNat"[k (n + k)]], "grassmannianDimensionMathlib"];
refuse["sumFalseAt24", "integerToLean"[GrassmannianDimension[2, "integerOfNatural"[4]]] == "Int.ofNat"[2 (4 + 2)], "signedAtNatural"[2, 4]];

If[KeyExistsQ[store, "PureMath.GrassmannianDimension.parameters_eq"],
    prove["grassmannianDimensionParameters",
        ForAll[{Typed[f, TypeUniverse[1]], Typed[i, "Field"[f]], Typed[k, NonNegativeIntegers], Typed[n, NonNegativeIntegers], Typed[h, k <= n]},
            "integerToLean"[GrassmannianDimension[k, "integerOfNatural"[n]]] == "Int.ofNat"[Construct["PureMath.GrassmannianDimension.parameters", f, i, n, k]]],
        Function[{Typed[f, TypeUniverse[1]], Typed[i, "Field"[f]], Typed[k, NonNegativeIntegers], Typed[n, NonNegativeIntegers], Typed[h, k <= n]},
            "equalityTransitivity"["grassmannianDimensionMathlib"[k, n, h],
                "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Int.ofNat"[z]], Construct["PureMath.GrassmannianDimension.parameters_eq", f, i, n, k]]]]
    ],
    Print["not in this slice: the dimension of the space of matrices"]
];
finish[]
