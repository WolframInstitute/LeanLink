(* wolframscript -f CongruentQ.wls slice.wxf : PureMath's CongruentQ, as TypeTheory reads its definition, is Mathlib's
   Int.ModEq of the integers' images, for all a and b and every positive m. The slice has the facts of CongruentQ.lean and
   IntegerConversion.lean. PUREMATH_DIR names PureMath's paclet folder, at e1b59ab17. *)
Get[FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName]], "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
store = importStore[Last[$ScriptCommandLine]];
native["IntegerConversion/IntegerConversion.wl"];
store = readStore[store, TypeTheoryFormalize[CongruentQ, base]];

(* the image of (a - b) - m q *)
prove["differenceRemainderToLean",
    ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[q, Integers], Typed[m, NonNegativeIntegers]},
        "integerToLean"["integerSubtraction"["integerSubtraction"[a, b], "integerMultiplication"["integerOfNatural"[m], q]]] ==
            "Int.sub"["Int.sub"["integerToLean"[a], "integerToLean"[b]], "Int.mul"["Int.ofNat"[m], "integerToLean"[q]]]],
    Function[{Typed[a, Integers], Typed[b, Integers], Typed[q, Integers], Typed[m, NonNegativeIntegers]}, "equalityTransitivity"[
        "integerToLeanSubtraction"["integerSubtraction"[a, b], "integerMultiplication"["integerOfNatural"[m], q]],
        "equalityTransitivity"[
            "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.sub"[z, "integerToLean"["integerMultiplication"["integerOfNatural"[m], q]]]], "integerToLeanSubtraction"[a, b]],
            "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.sub"["Int.sub"["integerToLean"[a], "integerToLean"[b]], z]],
                "equalityTransitivity"["integerToLeanMultiplication"["integerOfNatural"[m], q],
                    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"[z, "integerToLean"[q]]], "integerToLeanOfNatural"[m]]]]
        ]
    ]]
];
prove["divisibleToModEq",
    ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[m, NonNegativeIntegers]},
        Implies["integerMod"["integerSubtraction"[a, b], "integerOfNatural"[m]] == "integerOfNatural"[0], "Int.ModEq"["Int.ofNat"[m], "integerToLean"[a], "integerToLean"[b]]]],
    Function[{Typed[a, Integers], Typed[b, Integers], Typed[m, NonNegativeIntegers], Typed[h, "integerMod"["integerSubtraction"[a, b], "integerOfNatural"[m]] == "integerOfNatural"[0]]},
        "PureMath.CongruentQ.of_remainder"["integerToLean"[a], "integerToLean"[b], "integerToLean"["integerQuotient"["integerSubtraction"[a, b], "integerOfNatural"[m]]], m,
            "equalityTransitivity"["equalitySymmetry"["differenceRemainderToLean"[a, b, "integerQuotient"["integerSubtraction"[a, b], "integerOfNatural"[m]], m]],
                "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, Integers]}, "integerToLean"[z]], h], "integerToLeanOfNatural"[0]]]]]
];
(* a - b is m times an integer, the one Lean gives read back *)
prove["differenceMultiple",
    ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[m, NonNegativeIntegers], Typed[z, "Int"]},
        Implies["Int.sub"["integerToLean"[a], "integerToLean"[b]] == "Int.mul"["Int.ofNat"[m], z],
            "integerSubtraction"[a, b] == "integerMultiplication"["integerOfNatural"[m], "integerFromLean"[z]]]],
    Function[{Typed[a, Integers], Typed[b, Integers], Typed[m, NonNegativeIntegers], Typed[z, "Int"], Typed[h, "Int.sub"["integerToLean"[a], "integerToLean"[b]] == "Int.mul"["Int.ofNat"[m], z]]},
        "integerToLeanInjective"["integerSubtraction"[a, b], "integerMultiplication"["integerOfNatural"[m], "integerFromLean"[z]],
            "equalityTransitivity"["integerToLeanSubtraction"[a, b], "equalityTransitivity"[h, "equalitySymmetry"[
                "equalityTransitivity"["integerToLeanMultiplication"["integerOfNatural"[m], "integerFromLean"[z]],
                    "equalityTransitivity"[
                        "equalityCongruence"[Function[{Typed[i, "Int"]}, "Int.mul"[i, "integerToLean"["integerFromLean"[z]]]], "integerToLeanOfNatural"[m]],
                        "equalityCongruence"[Function[{Typed[i, "Int"]}, "Int.mul"["Int.ofNat"[m], i]], "integerToLeanFromLean"[z]]
                    ]]]]]]]
];
prove["modEqToDivisible",
    ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[m, NonNegativeIntegers], Typed[hm, m > 0]},
        Implies["Int.ModEq"["Int.ofNat"[m], "integerToLean"[a], "integerToLean"[b]], "integerMod"["integerSubtraction"[a, b], "integerOfNatural"[m]] == "integerOfNatural"[0]]],
    Function[{Typed[a, Integers], Typed[b, Integers], Typed[m, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, ForAll[{Typed[hm, i > 0]},
            Implies["Int.ModEq"["Int.ofNat"[i], "integerToLean"[a], "integerToLean"[b]], "integerMod"["integerSubtraction"[a, b], "integerOfNatural"[i]] == "integerOfNatural"[0]]]],
        Function[{Typed[hm, 0 > 0]}, InductiveRecursor[False][
            Function[{Typed[f, False]}, Implies["Int.ModEq"["Int.ofNat"[0], "integerToLean"[a], "integerToLean"[b]], "integerMod"["integerSubtraction"[a, b], "integerOfNatural"[0]] == "integerOfNatural"[0]]],
            "successorNotLessEqualZero"[0, hm]]],
        Function[{Typed[k, NonNegativeIntegers], Typed[ih, ForAll[{Typed[hm, k > 0]},
            Implies["Int.ModEq"["Int.ofNat"[k], "integerToLean"[a], "integerToLean"[b]], "integerMod"["integerSubtraction"[a, b], "integerOfNatural"[k]] == "integerOfNatural"[0]]]],
            Typed[hm, k + 1 > 0], Typed[h, "Int.ModEq"["Int.ofNat"[k + 1], "integerToLean"[a], "integerToLean"[b]]]},
            InductiveRecursor[Exists][
                Function[{Typed[w, Exists[{Typed[z, "Int"]}, "Int.sub"["integerToLean"[a], "integerToLean"[b]] == "Int.mul"["Int.ofNat"[k + 1], z]]]}, "integerMod"["integerSubtraction"[a, b], "integerOfNatural"[k + 1]] == "integerOfNatural"[0]],
                Function[{Typed[z, "Int"], Typed[e, "Int.sub"["integerToLean"[a], "integerToLean"[b]] == "Int.mul"["Int.ofNat"[k + 1], z]]}, Construct["equalitySubstitution", Integers,
                    Function[{Typed[x, Integers]}, "integerMod"[x, "integerOfNatural"[k + 1]] == "integerOfNatural"[0]],
                    "integerMultiplication"["integerOfNatural"[k + 1], "integerFromLean"[z]], "integerSubtraction"[a, b],
                    "equalitySymmetry"["differenceMultiple"[a, b, k + 1, z, e]], "integerDivisibleMultiple"[k, "integerFromLean"[z]]]],
                "PureMath.CongruentQ.multiple"["integerToLean"[a], "integerToLean"[b], k + 1, h]
            ]],
        m
    ]]
];
prove["congruentQMathlib",
    ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[m, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]},
        Equivalent[CongruentQ[a, b, m], "Int.ModEq"["Int.ofNat"[m[["element"]]], "integerToLean"[a], "integerToLean"[b]]]],
    Function[{Typed[a, Integers], Typed[b, Integers], Typed[m, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]},
        "equivalentIntroduction"["divisibleToModEq"[a, b, m[["element"]]], "modEqToDivisible"[a, b, m[["element"]], m[["proof"]]]]]
];
refuse["congruentQFalse",
    ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[m, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]},
        Equivalent[CongruentQ[a, b, m], "Int.ModEq"["Int.ofNat"[m[["element"]]], "integerToLean"[a], "integerToLean"["integerAddition"[b, "integerOfNatural"[1]]]]]],
    Function[{Typed[a, Integers], Typed[b, Integers], Typed[m, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]},
        "equivalentIntroduction"["divisibleToModEq"[a, b, m[["element"]]], "modEqToDivisible"[a, b, m[["element"]], m[["proof"]]]]]
];
finish[]
