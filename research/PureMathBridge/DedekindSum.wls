(* wolframscript -f DedekindSum.wls slice.wxf : PureMath's DedekindSum[d, c], as TypeTheory reads its definition, is the sum
   of products of sawtooths, for every integer d and every c > 0, coprime or not. The steps are apart: the fold over the
   integers is the sum of residues (dedekindFoldToLean), and that sum over 4 c^2 is the sum of sawtooths
   (PureMath.residueSum_eq, in DedekindSum.lean). The slice has the theorems DedekindSum.roots.txt names. PUREMATH_DIR names
   PureMath's paclet folder, at e1b59ab17. *)
research = ParentDirectory[DirectoryName[$InputFileName]];
Get[FileNameJoin[{research, "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
store = importStore[Last[$ScriptCommandLine]];
native["IntegerConversion/IntegerConversion.wl"];
native["NumberTheory/NaturalFunctions.wl"];
native["NumberTheory/IntegerFunctions.wl"];
native["IntegerConversion/RationalConversion.wl"];
native["NumberTheory/RationalProducts.wl"];
store = readStore[store, TypeTheoryFormalize[Unevaluated[DedekindSum], store]];

define["dedekindRemainder", Typed[
    Function[{Typed[d, Integers], Typed[c, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, "integerMod"["integerMultiplication"["integerOfNatural"[k], d], "integerOfNatural"[c]]],
    TypeSpecifier[{Integers, NonNegativeIntegers, NonNegativeIntegers} -> Integers]
]];
(* 2 x - c, and the product at k *)
define["dedekindFactor", Typed[
    Function[{Typed[x, Integers], Typed[c, NonNegativeIntegers]}, "integerSubtraction"["integerMultiplication"["integerOfNatural"[2], x], "integerOfNatural"[c]]],
    TypeSpecifier[{Integers, NonNegativeIntegers} -> Integers]
]];
define["dedekindFold", Typed[
    Function[{Typed[d, Integers], Typed[c, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[k, NonNegativeIntegers]}, Integers],
        "integerOfNatural"[0],
        Function[{Typed[k, NonNegativeIntegers], Typed[s, Integers]}, If["dedekindRemainder"[d, c, k + 1] == "integerOfNatural"[0], s,
            "integerAddition"[s, "integerMultiplication"["dedekindFactor"["integerOfNatural"[k + 1], c], "dedekindFactor"["dedekindRemainder"[d, c, k + 1], c]]]]],
        m
    ]],
    TypeSpecifier[{Integers, NonNegativeIntegers, NonNegativeIntegers} -> Integers]
]];
proveChain["dedekindRemainderToLean",
    ForAll[{Typed[d, Integers], Typed[c, NonNegativeIntegers], Typed[k, NonNegativeIntegers]},
        "integerToLean"["dedekindRemainder"[d, c, k]] == "Int.fmod"["Int.mul"["Int.ofNat"[k], "integerToLean"[d]], "Int.ofNat"[c]]],
    {Typed[d, Integers], Typed[c, NonNegativeIntegers], Typed[k, NonNegativeIntegers]},
    "integerModMathlib"["integerMultiplication"["integerOfNatural"[k], d], "integerOfNatural"[c]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.fmod"["integerToLean"["integerMultiplication"["integerOfNatural"[k], d]], z]], "integerToLeanOfNatural"[c]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.fmod"[z, "Int.ofNat"[c]]], "integerToLeanMultiplication"["integerOfNatural"[k], d]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.fmod"["Int.mul"[z, "integerToLean"[d]], "Int.ofNat"[c]]], "integerToLeanOfNatural"[k]]
];
proveChain["dedekindFactorToLean",
    ForAll[{Typed[x, Integers], Typed[c, NonNegativeIntegers], Typed[u, "Int"], Typed[h, "integerToLean"[x] == u]},
        "integerToLean"["dedekindFactor"[x, c]] == "Int.sub"["Int.mul"["Int.ofNat"[2], u], "Int.ofNat"[c]]],
    {Typed[x, Integers], Typed[c, NonNegativeIntegers], Typed[u, "Int"], Typed[h, "integerToLean"[x] == u]},
    "integerToLeanSubtraction"["integerMultiplication"["integerOfNatural"[2], x], "integerOfNatural"[c]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.sub"["integerToLean"["integerMultiplication"["integerOfNatural"[2], x]], z]], "integerToLeanOfNatural"[c]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.sub"[z, "Int.ofNat"[c]]], "integerToLeanMultiplication"["integerOfNatural"[2], x]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.sub"["Int.mul"[z, "integerToLean"[x]], "Int.ofNat"[c]]], "integerToLeanOfNatural"[2]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.sub"["Int.mul"["Int.ofNat"[2], z], "Int.ofNat"[c]]], h]
];
With[{
    r = Unevaluated["Int.fmod"["Int.mul"["Int.ofNat"[k + 1], "integerToLean"[d]], "Int.ofNat"[c]]],
    term = Unevaluated["integerMultiplication"["dedekindFactor"["integerOfNatural"[k + 1], c], "dedekindFactor"["dedekindRemainder"[d, c, k + 1], c]]],
    first = Unevaluated["Int.sub"["Int.mul"["Int.ofNat"[2], "Int.ofNat"[k + 1]], "Int.ofNat"[c]]]
},
proveChain["dedekindStepToLean",
    ForAll[{Typed[d, Integers], Typed[c, NonNegativeIntegers], Typed[k, NonNegativeIntegers], Typed[s, Integers], Typed[ih, "integerToLean"[s] == "PureMath.residueSum"["integerToLean"[d], c, k]]},
        "integerToLean"["integerAddition"[s, term]] ==
            "Int.add"["PureMath.residueSum"["integerToLean"[d], c, k], "Int.mul"[first, "Int.sub"["Int.mul"["Int.ofNat"[2], r], "Int.ofNat"[c]]]]],
    {Typed[d, Integers], Typed[c, NonNegativeIntegers], Typed[k, NonNegativeIntegers], Typed[s, Integers], Typed[ih, "integerToLean"[s] == "PureMath.residueSum"["integerToLean"[d], c, k]]},
    "integerToLeanAddition"[s, term],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"[z, "integerToLean"[term]]], ih],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"["PureMath.residueSum"["integerToLean"[d], c, k], z]],
        "integerToLeanMultiplication"["dedekindFactor"["integerOfNatural"[k + 1], c], "dedekindFactor"["dedekindRemainder"[d, c, k + 1], c]]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"["PureMath.residueSum"["integerToLean"[d], c, k], "Int.mul"[z, "integerToLean"["dedekindFactor"["dedekindRemainder"[d, c, k + 1], c]]]]],
        "dedekindFactorToLean"["integerOfNatural"[k + 1], c, "Int.ofNat"[k + 1], "integerToLeanOfNatural"[k + 1]]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"["PureMath.residueSum"["integerToLean"[d], c, k], "Int.mul"[first, z]]],
        "dedekindFactorToLean"["dedekindRemainder"[d, c, k + 1], c, r, "dedekindRemainderToLean"[d, c, k + 1]]]
];
prove["dedekindFoldToLean",
    ForAll[{Typed[d, Integers], Typed[c, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, "integerToLean"["dedekindFold"[d, c, m]] == "PureMath.residueSum"["integerToLean"[d], c, m]],
    Function[{Typed[d, Integers], Typed[c, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[j, NonNegativeIntegers]}, "integerToLean"["dedekindFold"[d, c, j]] == "PureMath.residueSum"["integerToLean"[d], c, j]],
        "equalityTransitivity"["integerToLeanOfNatural"[0], "PureMath.residueSum_zero"["integerToLean"[d], c]],
        Function[{Typed[k, NonNegativeIntegers], Typed[ih, "integerToLean"["dedekindFold"[d, c, k]] == "PureMath.residueSum"["integerToLean"[d], c, k]]},
            "decisionToLean"["integerEqualityDecidable"["dedekindRemainder"[d, c, k + 1], "integerOfNatural"[0]],
                "dedekindFold"[d, c, k],
                With[{s = "dedekindFold"[d, c, k]}, "integerAddition"[s, term]],
                "PureMath.residueSum"["integerToLean"[d], c, k + 1],
                Function[{Typed[e, "dedekindRemainder"[d, c, k + 1] == "integerOfNatural"[0]]}, "equalityTransitivity"[ih, "PureMath.residueSum_skip"["integerToLean"[d], c, k,
                    "equalityTransitivity"["equalitySymmetry"["dedekindRemainderToLean"[d, c, k + 1]],
                        "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, Integers]}, "integerToLean"[z]], e], "integerToLeanOfNatural"[0]]]]]],
                Function[{Typed[e, Not["dedekindRemainder"[d, c, k + 1] == "integerOfNatural"[0]]]}, "equalityTransitivity"["dedekindStepToLean"[d, c, k, "dedekindFold"[d, c, k], ih],
                    "PureMath.residueSum_step"["integerToLean"[d], c, k, Function[{Typed[g, r == "Int.ofNat"[0]]},
                        e["integerToLeanInjective"["dedekindRemainder"[d, c, k + 1], "integerOfNatural"[0],
                            "equalityTransitivity"["dedekindRemainderToLean"[d, c, k + 1], "equalityTransitivity"[g, "equalitySymmetry"["integerToLeanOfNatural"[0]]]]]]]]]]
            ]],
        m
    ]]
]
];

With[{q = Unevaluated["rationalOfInteger"["integerOfNatural"[c]]], w = Unevaluated["Rat.ofInt"["Int.ofNat"[c]]], one = Unevaluated["Rat.ofInt"["Int.ofNat"[1]]]},
prove["dedekindSquareToRat",
    ForAll[{Typed[c, NonNegativeIntegers]}, "rationalToLean"["rationalMultiplication"["rationalOfInteger"["integerOfNatural"[4]], "rationalPower"[q, 2]]] ==
        "Rat.mul"["Rat.ofInt"["Int.ofNat"[4]], "Rat.mul"["Rat.mul"[one, w], w]]],
    Function[{Typed[c, NonNegativeIntegers]}, "productToRat"["rationalOfInteger"["integerOfNatural"[4]], "rationalPower"[q, 2], "Rat.ofInt"["Int.ofNat"[4]], "Rat.mul"["Rat.mul"[one, w], w], "naturalToRat"[4],
        "productToRat"["rationalPower"[q, 1], q, "Rat.mul"[one, w], w, "productToRat"["rationalOfInteger"["integerOfNatural"[1]], q, one, w, "naturalToRat"[1], "naturalToRat"[c]], "naturalToRat"[c]]]]
]
];
With[{
    positive = Unevaluated[Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]],
    square = Unevaluated["rationalMultiplication"["rationalOfInteger"["integerOfNatural"[4]], "rationalPower"["rationalOfInteger"["integerOfNatural"[c[["element"]]]], 2]]],
    leanSquare = Unevaluated["Rat.mul"["Rat.ofInt"["Int.ofNat"[4]], "Rat.mul"["Rat.mul"["Rat.ofInt"["Int.ofNat"[1]], "Rat.ofInt"["Int.ofNat"[c[["element"]]]]], "Rat.ofInt"["Int.ofNat"[c[["element"]]]]]]],
    fold = Unevaluated["dedekindFold"[d, c[["element"]], Subtract[c[["element"]], 1]]],
    sum = Unevaluated["PureMath.residueSum"["integerToLean"[d], c[["element"]], Subtract[c[["element"]], 1]]]
},
(* the definition as read, over the sum of residues *)
prove["dedekindResidues",
    ForAll[{Typed[d, Integers], Typed[c, positive]}, "rationalToLean"[DedekindSum[d, c]] == "Rat.mul"["Rat.ofInt"[sum], "Rat.inv"[leanSquare]]],
    Function[{Typed[d, Integers], Typed[c, positive]}, "productToRat"["rationalOfInteger"[fold], "rationalInverse"[square], "Rat.ofInt"[sum], "Rat.inv"[leanSquare],
        "equalityTransitivity"["rationalToLeanOfInteger"[fold], "equalityCongruence"[Function[{Typed[z, "Int"]}, "Rat.ofInt"[z]], "dedekindFoldToLean"[d, c[["element"]], Subtract[c[["element"]], 1]]]],
        "equalityTransitivity"["rationalToLeanInverse"[square], "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.inv"[z]], "dedekindSquareToRat"[c[["element"]]]]]]]
];
prove["dedekindSumMathlib",
    ForAll[{Typed[d, Integers], Typed[c, positive]}, "rationalToLean"[DedekindSum[d, c]] == "PureMath.dedekindSum"["integerToLean"[d], c[["element"]]]],
    Function[{Typed[d, Integers], Typed[c, positive]}, "equalityTransitivity"["dedekindResidues"[d, c],
        "PureMath.residueSum_eq"["integerToLean"[d], c[["element"]], "lessEqualToLean"[1, c[["element"]], c[["proof"]]]]]]
];
(* the branch at 0, where it can be seen: d = 4, c = 8, k = 2, whose first factor 2 k - c is -4 *)
prove["zeroBranch", "dedekindRemainder"["integerOfNatural"[4], 8, 2] == "integerOfNatural"[0], Construct["decideSoundness", "dedekindRemainder"["integerOfNatural"[4], 8, 2] == "integerOfNatural"[0], "integerEqualityDecidable"["dedekindRemainder"["integerOfNatural"[4], 8, 2], "integerOfNatural"[0]], "equalityReflexivity"["true"]]];
prove["zeroBranchSkips", "dedekindFold"["integerOfNatural"[4], 8, 2] == "dedekindFold"["integerOfNatural"[4], 8, 1], "equalityReflexivity"["dedekindFold"["integerOfNatural"[4], 8, 1]]];
prove["zeroBranchFirstFactor", "dedekindFactor"["integerOfNatural"[2], 8] == "integerNegation"["integerOfNatural"[4]], Construct["decideSoundness", "dedekindFactor"["integerOfNatural"[2], 8] == "integerNegation"["integerOfNatural"[4]], "integerEqualityDecidable"["dedekindFactor"["integerOfNatural"[2], 8], "integerNegation"["integerOfNatural"[4]]], "equalityReflexivity"["true"]]];
refuse["zeroBranchMissed", "dedekindFold"["integerOfNatural"[4], 8, 2] == "integerAddition"["dedekindFold"["integerOfNatural"[4], 8, 1], "integerOfNatural"[32]], "zeroBranchSkips"];
refuse["withoutTheSquare", ForAll[{Typed[d, Integers], Typed[c, positive]}, "rationalToLean"[DedekindSum[d, c]] == "Rat.ofInt"[sum]], "dedekindResidues"];
refuse["argumentsSwapped",
    ForAll[{Typed[d, positive], Typed[c, positive]}, "rationalToLean"[DedekindSum["integerOfNatural"[d[["element"]]], c]] == "PureMath.dedekindSum"["integerToLean"["integerOfNatural"[c[["element"]]]], d[["element"]]]],
    Function[{Typed[d, positive], Typed[c, positive]}, "dedekindSumMathlib"["integerOfNatural"[d[["element"]]], c]]];
prove["argumentsInOrder",
    ForAll[{Typed[d, positive], Typed[c, positive]}, "rationalToLean"[DedekindSum["integerOfNatural"[d[["element"]]], c]] == "PureMath.dedekindSum"["integerToLean"["integerOfNatural"[d[["element"]]]], c[["element"]]]],
    Function[{Typed[d, positive], Typed[c, positive]}, "dedekindSumMathlib"["integerOfNatural"[d[["element"]]], c]]]
];
finish[]
