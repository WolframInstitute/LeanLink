(* wolframscript -f Discriminants.wls slice.wxf : what Tau Ceti (v4.36.0, commit d91980bdc2) proves of Mathlib's fundamental
   discriminants, for PureMath's FundamentalDiscriminantQ, in TypeTheory's own integers: the product of two coprime ones is one,
   and none is a multiple of 16. The predicate is Mathlib's, by PureMathBridge/Discriminants.wls; Tau Ceti has no other. The
   slice has the theorems Discriminants.roots.txt names. PUREMATH_DIR names PureMath's paclet folder, at e1b59ab17. *)
research = ParentDirectory[DirectoryName[$InputFileName]];
Get[FileNameJoin[{research, "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
store = importStore[Last[$ScriptCommandLine]];
after["PureMathBridge/Discriminants.wls"];

With[{combination = Unevaluated["integerAddition"["integerMultiplication"[u, d], "integerMultiplication"[v, e]]]},
proveChain["combinationToLean",
    ForAll[{Typed[d, Integers], Typed[e, Integers], Typed[u, Integers], Typed[v, Integers]},
        "integerToLean"[combination] == "Int.add"["Int.mul"["integerToLean"[u], "integerToLean"[d]], "Int.mul"["integerToLean"[v], "integerToLean"[e]]]],
    {Typed[d, Integers], Typed[e, Integers], Typed[u, Integers], Typed[v, Integers]},
    "integerToLeanAddition"["integerMultiplication"[u, d], "integerMultiplication"[v, e]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"[z, "integerToLean"["integerMultiplication"[v, e]]]], "integerToLeanMultiplication"[u, d]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"["Int.mul"["integerToLean"[u], "integerToLean"[d]], z]], "integerToLeanMultiplication"[v, e]]
];
(* u d + v e = 1 says that d and e are coprime *)
prove["fundamentalDiscriminantProduct",
    ForAll[{Typed[d, Integers], Typed[e, Integers], Typed[u, Integers], Typed[v, Integers]}, Implies[Typed[combination, Integers] == "integerOfNatural"[1],
        Implies[FundamentalDiscriminantQ[d], Implies[FundamentalDiscriminantQ[e], FundamentalDiscriminantQ["integerMultiplication"[d, e]]]]]],
    Function[{Typed[d, Integers], Typed[e, Integers], Typed[u, Integers], Typed[v, Integers], Typed[h, Typed[combination, Integers] == "integerOfNatural"[1]], Typed[f, FundamentalDiscriminantQ[d]], Typed[g, FundamentalDiscriminantQ[e]]},
        "backward"["fundamentalDiscriminantMathlib"["integerMultiplication"[d, e]],
            Construct["equalitySubstitution", "Int", Function[{Typed[z, "Int"]}, "PureMath.FundamentalDiscriminant"[z]], "Int.mul"["integerToLean"[d], "integerToLean"[e]], "integerToLean"["integerMultiplication"[d, e]], "equalitySymmetry"["integerToLeanMultiplication"[d, e]],
                "PureMath.fundamentalDiscriminant_mul"["integerToLean"[d], "integerToLean"[e], "integerToLean"[u], "integerToLean"[v],
                    "equalityTransitivity"["equalitySymmetry"["combinationToLean"[d, e, u, v]],
                        "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, Integers]}, "integerToLean"[z]], h], "integerToLeanOfNatural"[1]]],
                    "forward"["fundamentalDiscriminantMathlib"[d], f], "forward"["fundamentalDiscriminantMathlib"[e], g]]]]]
];
refuse["fundamentalDiscriminantProductUnconditional",
    ForAll[{Typed[d, Integers], Typed[e, Integers], Typed[u, Integers], Typed[v, Integers]},
        Implies[FundamentalDiscriminantQ[d], Implies[FundamentalDiscriminantQ[e], FundamentalDiscriminantQ["integerMultiplication"[d, e]]]]],
    "fundamentalDiscriminantProduct"]
];
prove["fundamentalDiscriminantSixteen",
    ForAll[{Typed[d, Integers], Typed[q, Integers]}, Implies[FundamentalDiscriminantQ[d], Not[d == "integerMultiplication"["integerOfNatural"[16], q]]]],
    Function[{Typed[d, Integers], Typed[q, Integers], Typed[f, FundamentalDiscriminantQ[d]], Typed[h, d == "integerMultiplication"["integerOfNatural"[16], q]]},
        "PureMath.fundamentalDiscriminant_sixteen"["integerToLean"[d], "integerToLean"[q], "forward"["fundamentalDiscriminantMathlib"[d], f],
            "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, Integers]}, "integerToLean"[z]], h],
                "equalityTransitivity"["integerToLeanMultiplication"["integerOfNatural"[16], q],
                    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"[z, "integerToLean"[q]]], "integerToLeanOfNatural"[16]]]]]]
];
refuse["fundamentalDiscriminantEight",
    ForAll[{Typed[d, Integers], Typed[q, Integers]}, Implies[FundamentalDiscriminantQ[d], Not[d == "integerMultiplication"["integerOfNatural"[8], q]]]],
    "fundamentalDiscriminantSixteen"];
finish[]
