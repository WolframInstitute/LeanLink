(* wolframscript -f Kronecker.wls slice.wxf : KroneckerSymbol and JacobiSymbol, as TypeTheory defines them, are the Kronecker symbol of
   Tau Ceti (v4.36.0, commit d91980bdc2), TauCeti.kroneckerSym, at every pair of integers. Mathlib has the Jacobi symbol alone;
   NumberTheory/Kronecker.wl proves the two the symbol Kronecker.lean makes of Mathlib's functions, and
   TypeTheory.kronecker_eq_tauCeti, in KroneckerTauCeti.lean, proves that Tau Ceti's. What Tau Ceti proves of it then holds of
   KroneckerSymbol, in TypeTheory's own integers: it is multiplicative above, over nonzero factors, and for a discriminant d,
   which is 0 or 1 mod 4, KroneckerSymbol[d, n] has the period d. The slice has the theorems Kronecker.roots.txt names. *)
research = ParentDirectory[DirectoryName[$InputFileName]];
Get[FileNameJoin[{research, "BridgeChecks.wl"}]];
store = importStore[Last[$ScriptCommandLine]];
native["IntegerConversion/IntegerConversion.wl"];
Scan[native["NumberTheory/" <> #]&, {"NaturalFunctions.wl", "IntegerFunctions.wl", "JacobiSymbol.wl", "Kronecker.wl"}];

proveChain["kroneckerTauCeti",
    ForAll[{Typed[a, Integers], Typed[n, Integers]}, "integerToLean"[KroneckerSymbol[a, n]] == "TauCeti.kroneckerSym"["integerToLean"[a], "integerToLean"[n]]],
    {Typed[a, Integers], Typed[n, Integers]},
    "kroneckerMathlib"[a, n],
    "TypeTheory.kronecker_eq_tauCeti"["integerToLean"[a], "integerToLean"[n]]
];
proveChain["jacobiTauCeti",
    ForAll[{Typed[a, Integers], Typed[n, Integers]}, "integerToLean"[JacobiSymbol[a, n]] == "TauCeti.kroneckerSym"["integerToLean"[a], "integerToLean"[n]]],
    {Typed[a, Integers], Typed[n, Integers]},
    "jacobiMathlib"[a, n],
    "TypeTheory.kronecker_eq_tauCeti"["integerToLean"[a], "integerToLean"[n]]
];
refuse["kroneckerTauCetiSwapped",
    ForAll[{Typed[a, Integers], Typed[n, Integers]}, "integerToLean"[KroneckerSymbol[a, n]] == "TauCeti.kroneckerSym"["integerToLean"[n], "integerToLean"[a]]], "kroneckerTauCeti"];

(* an integer that is not 0 has an image that is not *)
prove["nonzeroToLean",
    ForAll[{Typed[a, Integers]}, Implies[Not[a == "integerOfNatural"[0]], Not["integerToLean"[a] == "Int.ofNat"[0]]]],
    Function[{Typed[a, Integers], Typed[h, Not[a == "integerOfNatural"[0]]], Typed[e, "integerToLean"[a] == "Int.ofNat"[0]]},
        h["integerToLeanInjective"[a, "integerOfNatural"[0], "equalityTransitivity"[e, "equalitySymmetry"["integerToLeanOfNatural"[0]]]]]]
];
prove["kroneckerProduct",
    ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[n, Integers]}, Implies[Not[a == "integerOfNatural"[0]], Implies[Not[b == "integerOfNatural"[0]],
        KroneckerSymbol["integerMultiplication"[a, b], n] == "integerMultiplication"[KroneckerSymbol[a, n], KroneckerSymbol[b, n]]]]],
    Function[{Typed[a, Integers], Typed[b, Integers], Typed[n, Integers], Typed[f, Not[a == "integerOfNatural"[0]]], Typed[g, Not[b == "integerOfNatural"[0]]]},
        "integerToLeanInjective"[KroneckerSymbol["integerMultiplication"[a, b], n], "integerMultiplication"[KroneckerSymbol[a, n], KroneckerSymbol[b, n]],
            "equalityTransitivity"["kroneckerMathlib"["integerMultiplication"[a, b], n],
                "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "TypeTheory.kronecker"[z, "integerToLean"[n]]], "integerToLeanMultiplication"[a, b]],
                    "equalityTransitivity"["TypeTheory.kronecker_mul_left"["integerToLean"[a], "integerToLean"[b], "integerToLean"[n], "nonzeroToLean"[a, f], "nonzeroToLean"[b, g]],
                        "equalitySymmetry"["equalityTransitivity"["integerToLeanMultiplication"[KroneckerSymbol[a, n], KroneckerSymbol[b, n]],
                            "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"[z, "integerToLean"[KroneckerSymbol[b, n]]]], "kroneckerMathlib"[a, n]],
                                "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"["TypeTheory.kronecker"["integerToLean"[a], "integerToLean"[n]], z]], "kroneckerMathlib"[b, n]]]]]]]]]]
];
(* at a = 0, b = -1, n = -1 the two sides are 1 and -1 *)
refuse["kroneckerProductUnconditional",
    ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[n, Integers]},
        KroneckerSymbol["integerMultiplication"[a, b], n] == "integerMultiplication"[KroneckerSymbol[a, n], KroneckerSymbol[b, n]]], "kroneckerProduct"];

proveChain["shiftByMultipleToLean",
    ForAll[{Typed[n, Integers], Typed[k, Integers], Typed[d, Integers]},
        "integerToLean"["integerAddition"[n, "integerMultiplication"[k, d]]] == "Int.add"["integerToLean"[n], "Int.mul"["integerToLean"[k], "integerToLean"[d]]]],
    {Typed[n, Integers], Typed[k, Integers], Typed[d, Integers]},
    "integerToLeanAddition"[n, "integerMultiplication"[k, d]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"["integerToLean"[n], z]], "integerToLeanMultiplication"[k, d]]
];
proveChain["fourTimesToLean",
    ForAll[{Typed[q, Integers]}, "integerToLean"["integerMultiplication"["integerOfNatural"[4], q]] == "Int.mul"["Int.ofNat"[4], "integerToLean"[q]]],
    {Typed[q, Integers]},
    "integerToLeanMultiplication"["integerOfNatural"[4], q],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.mul"[z, "integerToLean"[q]]], "integerToLeanOfNatural"[4]]
];
With[{shifted = Unevaluated["integerAddition"[n, "integerMultiplication"[k, d]]], four = Unevaluated["integerMultiplication"["integerOfNatural"[4], q]]},
prove["kroneckerPeriodicZero",
    ForAll[{Typed[d, Integers], Typed[n, Integers], Typed[k, Integers], Typed[q, Integers]}, Implies[d == Typed[four, Integers], KroneckerSymbol[d, shifted] == KroneckerSymbol[d, n]]],
    Function[{Typed[d, Integers], Typed[n, Integers], Typed[k, Integers], Typed[q, Integers], Typed[h, d == Typed[four, Integers]]},
        "integerToLeanInjective"[KroneckerSymbol[d, shifted], KroneckerSymbol[d, n],
            "equalityTransitivity"["kroneckerMathlib"[d, shifted],
                "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "TypeTheory.kronecker"["integerToLean"[d], z]], "shiftByMultipleToLean"[n, k, d]],
                    "equalityTransitivity"["TypeTheory.kronecker_periodic_zero"["integerToLean"[d], "integerToLean"[n], "integerToLean"[k], "integerToLean"[q],
                            "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, Integers]}, "integerToLean"[z]], h], "fourTimesToLean"[q]]],
                        "equalitySymmetry"["kroneckerMathlib"[d, n]]]]]]]
];
prove["kroneckerPeriodicOne",
    ForAll[{Typed[d, Integers], Typed[n, Integers], Typed[k, Integers], Typed[q, Integers]}, Implies[d == "integerAddition"[four, "integerOfNatural"[1]], KroneckerSymbol[d, shifted] == KroneckerSymbol[d, n]]],
    Function[{Typed[d, Integers], Typed[n, Integers], Typed[k, Integers], Typed[q, Integers], Typed[h, d == "integerAddition"[four, "integerOfNatural"[1]]]},
        "integerToLeanInjective"[KroneckerSymbol[d, shifted], KroneckerSymbol[d, n],
            "equalityTransitivity"["kroneckerMathlib"[d, shifted],
                "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "TypeTheory.kronecker"["integerToLean"[d], z]], "shiftByMultipleToLean"[n, k, d]],
                    "equalityTransitivity"["TypeTheory.kronecker_periodic_one"["integerToLean"[d], "integerToLean"[n], "integerToLean"[k], "integerToLean"[q],
                            "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, Integers]}, "integerToLean"[z]], h],
                                "equalityTransitivity"["integerToLeanAddition"[four, "integerOfNatural"[1]],
                                    "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"[z, "integerToLean"["integerOfNatural"[1]]]], "fourTimesToLean"[q]],
                                        "equalityCongruence"[Function[{Typed[z, "Int"]}, "Int.add"["Int.mul"["Int.ofNat"[4], "integerToLean"[q]], z]], "integerToLeanOfNatural"[1]]]]]],
                        "equalitySymmetry"["kroneckerMathlib"[d, n]]]]]]]
];
refuse["kroneckerPeriodicUnconditional",
    ForAll[{Typed[d, Integers], Typed[n, Integers], Typed[k, Integers], Typed[q, Integers]}, KroneckerSymbol[d, shifted] == KroneckerSymbol[d, n]], "kroneckerPeriodicZero"]
];
finish[]
