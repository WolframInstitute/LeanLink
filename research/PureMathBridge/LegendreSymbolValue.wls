(* wolframscript -f LegendreSymbolValue.wls slice.wxf : PureMath's LegendreSymbolValue, as TypeTheory reads its definition,
   is Mathlib's Legendre symbol at every odd prime q, and at -q the symbol at q, negated for a negative numerator. The
   reading drops PureMath's guards on the modulus, so the theorems state them. The slice is ../NumberTheory's, and
   PUREMATH_DIR names PureMath's paclet folder, at e1b59ab17. *)
research = ParentDirectory[DirectoryName[$InputFileName]];
Get[FileNameJoin[{research, "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
store = importStore[Last[$ScriptCommandLine]];
native["IntegerConversion/IntegerConversion.wl"];
Scan[Function[file, native["NumberTheory/" <> file]], {"NaturalFunctions.wl", "IntegerFunctions.wl", "JacobiSymbol.wl"}];
store = readStore[store, TypeTheoryFormalize[LegendreSymbolValue, base]];

prove["primeToLean", ForAll[{Typed[q, NonNegativeIntegers]}, Implies[PrimeQ[q], "Nat.Prime"[q]]],
    Function[{Typed[q, NonNegativeIntegers]}, InductiveRecursor[Equivalent][Function[{Typed[w, Equivalent[PrimeQ[q], "Nat.Prime"[q]]]}, Implies[PrimeQ[q], "Nat.Prime"[q]]],
        Function[{Typed[f, Implies[PrimeQ[q], "Nat.Prime"[q]]], Typed[g, Implies["Nat.Prime"[q], PrimeQ[q]]]}, f], "primeMathlib"[q]]]
];
prove["oddNegation", ForAll[{Typed[x, Integers]}, Implies[OddQ[x], OddQ["integerNegation"[x]]]],
    Function[{Typed[x, Integers], Typed[h, OddQ[x]]}, InductiveRecursor[Equivalent][
        Function[{Typed[w, Equivalent[OddQ["integerNegation"[x]], "TypeTheory.Odd"["integerToLean"["integerNegation"[x]]]]]}, OddQ["integerNegation"[x]]],
        Function[{Typed[f, Implies[OddQ["integerNegation"[x]], "TypeTheory.Odd"["integerToLean"["integerNegation"[x]]]]], Typed[g, Implies["TypeTheory.Odd"["integerToLean"["integerNegation"[x]]], OddQ["integerNegation"[x]]]]},
            g[Construct["equalitySubstitution", "Int", Function[{Typed[z, "Int"]}, "TypeTheory.Odd"[z]], "Int.neg"["integerToLean"[x]], "integerToLean"["integerNegation"[x]],
                "equalitySymmetry"["integerToLeanNegation"[x]],
                "TypeTheory.odd_neg"["integerToLean"[x], InductiveRecursor[Equivalent][
                    Function[{Typed[w, Equivalent[OddQ[x], "TypeTheory.Odd"["integerToLean"[x]]]]}, "TypeTheory.Odd"["integerToLean"[x]]],
                    Function[{Typed[k, Implies[OddQ[x], "TypeTheory.Odd"["integerToLean"[x]]]], Typed[l, Implies["TypeTheory.Odd"["integerToLean"[x]], OddQ[x]]]}, k[h]], "oddMathlib"[x]]]]]],
        "oddMathlib"["integerNegation"[x]]
    ]]
];
proveChain["legendreSymbolValueMathlib",
    ForAll[{Typed[a, Integers], Typed[q, NonNegativeIntegers], Typed[h, PrimeQ[q]], Typed[g, OddQ["integerOfNatural"[q]]]},
        "integerToLean"[LegendreSymbolValue[a, "integerOfNatural"[q]]] == "TypeTheory.legendre"[q, "primeToLean"[q, h], "integerToLean"[a]]],
    {Typed[a, Integers], Typed[q, NonNegativeIntegers], Typed[h, PrimeQ[q]], Typed[g, OddQ["integerOfNatural"[q]]]},
    "jacobiSymbolMathlib"[a, "integerOfNatural"[q], g],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "TypeTheory.signedJacobi"["integerToLean"[a], z]], "integerToLeanOfNatural"[q]],
    "TypeTheory.legendre_eq"["integerToLean"[a], q, "primeToLean"[q, h]]
];
proveChain["legendreSymbolValueNegativeMathlib",
    ForAll[{Typed[a, Integers], Typed[q, NonNegativeIntegers], Typed[h, PrimeQ[q]], Typed[g, OddQ["integerOfNatural"[q]]]},
        "integerToLean"[LegendreSymbolValue[a, "integerNegation"["integerOfNatural"[q]]]] == "TypeTheory.negativeLegendre"[q, "primeToLean"[q, h], "integerToLean"[a]]],
    {Typed[a, Integers], Typed[q, NonNegativeIntegers], Typed[h, PrimeQ[q]], Typed[g, OddQ["integerOfNatural"[q]]]},
    "jacobiSymbolMathlib"[a, "integerNegation"["integerOfNatural"[q]], "oddNegation"["integerOfNatural"[q], g]],
    "equalityCongruence"[Function[{Typed[z, "Int"]}, "TypeTheory.signedJacobi"["integerToLean"[a], z]], "negativeToLean"[q]],
    "TypeTheory.negativeLegendre_eq"["integerToLean"[a], q, "primeToLean"[q, h]]
];
(* without the sign, the value at a negative prime is another one, as at (-2, -7) *)
refuse["legendreSymbolValueNegativeFalse",
    ForAll[{Typed[a, Integers], Typed[q, NonNegativeIntegers], Typed[h, PrimeQ[q]], Typed[g, OddQ["integerOfNatural"[q]]]},
        "integerToLean"[LegendreSymbolValue[a, "integerNegation"["integerOfNatural"[q]]]] == "TypeTheory.legendre"[q, "primeToLean"[q, h], "integerToLean"[a]]],
    "legendreSymbolValueNegativeMathlib"];
finish[]
