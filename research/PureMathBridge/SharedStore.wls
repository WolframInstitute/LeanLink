(* wolframscript -f SharedStore.wls slice.wxf : PureMath's CompositionCount, as TypeTheory reads its definitions, proved
   equal to the Mathlib cardinalities in one store. The slice has the cones of PureMath.CompositionCount.source_eq and
   PureMath.CompositionCount_2.source_eq; with their proofs ("full") the kernel checks them too, and with statements only
   they are axioms, which the closures printed here then name. The slice is imported over "NumberTheory" under the
   dictionary that ../WolframNumberTheory/Dictionary.wls checks. TYPETHEORY_DIR, LEANLINK_DIR and PUREMATH_DIR name the
   paclet folders, PureMath's at e1b59ab17. The arities are two definitions of one name, so each has a store of its own. *)
Get[FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName]], "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
mathlib = importStore[Last[$ScriptCommandLine]];

(* === N -> N === *)
store = readStore[mathlib, TypeTheoryFormalize[CompositionCount, base, "Arity" -> 1]];
prove["compositionCountSource",
    ForAll[{Typed[n, NonNegativeIntegers]}, CompositionCount[n] == "PureMath.CompositionCount.source"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, CompositionCount[i] == "PureMath.CompositionCount.source"[i]],
        "equalityReflexivity"[1],
        Function[{Typed[j, NonNegativeIntegers], Typed[h, CompositionCount[j] == "PureMath.CompositionCount.source"[j]]}, "equalityReflexivity"[2^j]],
        n
    ]]
];
prove["compositionCountMathlib",
    ForAll[{Typed[n, NonNegativeIntegers]}, CompositionCount[n] == "PureMath.CompositionCount"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, "equalityTransitivity"["compositionCountSource"[n], "PureMath.CompositionCount.source_eq"[n]]]
];
refuse["compositionCountFalse",
    ForAll[{Typed[n, NonNegativeIntegers]}, CompositionCount[n] == "PureMath.CompositionCount"[n + 1]],
    Function[{Typed[n, NonNegativeIntegers]}, "equalityTransitivity"["compositionCountSource"[n], "PureMath.CompositionCount.source_eq"[n]]]
];

(* === {n > 0} -> {k > 0} -> N === *)
store = readStore[mathlib, TypeTheoryFormalize[CompositionCount, base, "Arity" -> 2]];
prove["leanLessEqual",
    ForAll[{TypedImplicit[m, NonNegativeIntegers], TypedImplicit[n, NonNegativeIntegers], Typed[h, m <= n]}, "Nat.le"[m, n]],
    Function[{TypedImplicit[m, NonNegativeIntegers], TypedImplicit[n, NonNegativeIntegers], Typed[h, m <= n]}, InductiveRecursor[LessEqual][
        Function[{Typed[j, NonNegativeIntegers], Typed[t, m <= j]}, "Nat.le"[m, j]],
        "Nat.le.refl",
        Function[{Typed[j, NonNegativeIntegers], Typed[t, m <= j], Typed[ih, "Nat.le"[m, j]]}, "Nat.le.step"[ih]],
        h
    ]]
];
native["NumberTheory/NaturalFunctions.wl", {"binomialMathlib"}];
(* for a pair of a number and its positivity, as the definition takes them *)
prove["compositionCountPartsMathlib",
    ForAll[{Typed[n, NonNegativeIntegers], Typed[hn, n > 0], Typed[k, NonNegativeIntegers], Typed[hk, k > 0]},
        CompositionCount["subtype"[n, hn], "subtype"[k, hk]] == "PureMath.CompositionCount\:2082"[n, k]],
    Function[{Typed[n, NonNegativeIntegers], Typed[hn, n > 0], Typed[k, NonNegativeIntegers], Typed[hk, k > 0]},
        "equalityTransitivity"["binomialMathlib"[Subtract[n, 1], Subtract[k, 1]], "PureMath.CompositionCount\:2082.source_eq"["leanLessEqual"[hn], "leanLessEqual"[hk]]]]
];
(* and so for every element of the two subtypes *)
prove["compositionCountPartsMathlibSubtype",
    ForAll[{Typed[n, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]], Typed[k, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]},
        CompositionCount[n, k] == "PureMath.CompositionCount\:2082"[n[["element"]], k[["element"]]]],
    Function[{Typed[n, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]], Typed[k, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]},
        "compositionCountPartsMathlib"[n[["element"]], n[["proof"]], k[["element"]], k[["proof"]]]]
];
refuse["compositionCountPartsFalse",
    ForAll[{Typed[n, NonNegativeIntegers], Typed[hn, n > 0], Typed[k, NonNegativeIntegers], Typed[hk, k > 0]},
        CompositionCount["subtype"[n, hn], "subtype"[k, hk]] == "PureMath.CompositionCount\:2082"[k, n]],
    Function[{Typed[n, NonNegativeIntegers], Typed[hn, n > 0], Typed[k, NonNegativeIntegers], Typed[hk, k > 0]},
        "equalityTransitivity"["binomialMathlib"[Subtract[n, 1], Subtract[k, 1]], "PureMath.CompositionCount\:2082.source_eq"["leanLessEqual"[hn], "leanLessEqual"[hk]]]]
];
finish[]
