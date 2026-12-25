(* wolframscript -f OverNumberTheory.wls slice.wxf : the Mathlib slice checked over TypeTheory's "NumberTheory", Lean's
   core names read as the Prelude's constants (Nat is NonNegativeIntegers, Eq is Equal, ...), so that a function of the
   library and its Mathlib counterpart are terms of one type in one store. TYPETHEORY_DIR and LEANLINK_DIR name the
   paclet folders. A theorem counts only where the new store holds it, and the false statements must be refused as
   type mismatches. Dictionary.wls checks the renaming itself. *)
Scan[PacletDirectoryLoad, {Environment["TYPETHEORY_DIR"], Environment["LEANLINK_DIR"]}];
Needs["WolframInstitute`TypeTheory`"]; Needs["Wolfram`LeanLink`"];
Get[Wolfram`LeanLink`Private`$typeTheoryTranslationFile];

env = Wolfram`LeanLink`Private`importExportSlice[Last[$ScriptCommandLine], TypeTheoryEnvironment["NumberTheory"], Wolfram`LeanLink`Private`$libraryLeanNames, True];
If[! MatchQ[env, TypeTheoryEnvironment[_Symbol]], Print["FAILED ", env]; Exit[3]];
Print["checked over NumberTheory: ", Length[env], " constants"];
SetTypeTheoryEnvironment[env];

$bad = 0;
SetAttributes[check, HoldAllComplete];
check[expected_, label_, name_, statement_, proof_] := Module[{t, r, held},
    {t, r} = AbsoluteTiming[Quiet[TypeTheoryEnvironment[env, {TypeTheoryTheorem[name, statement, proof]}]]];
    held = MatchQ[r, TypeTheoryEnvironment[_Symbol]] && KeyExistsQ[r, name] && Length[r] === Length[env] + 1;
    If[held =!= expected || ! (held || MatchQ[r, Failure["TypeMismatch", _]]), $bad++; Print["UNEXPECTED"]];
    Print[If[held, "proved   ", "refused  "], label, "  (", Round[t, 0.01], " s) ", If[held, "axioms " <> ToString[TypeTheoryAxiomClosure[TypeTheoryTerm[name, r]]], {First[r], StringTake[r["Message"], UpTo[120]]}]]
];

check[True, "EulerPhi[30] == Nat.totient 30", "phi", EulerPhi[30] == "Nat.totient"[30], "equalityReflexivity"[8]];
check[False, "EulerPhi[30] == Nat.totient 31", "phiFalse", EulerPhi[30] == "Nat.totient"[31], "equalityReflexivity"[8]];
check[True, "for all n, Factorial[n] == Nat.factorial n", "factorial",
    ForAll[{Typed[n, NonNegativeIntegers]}, Factorial[n] == "Nat.factorial"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, Factorial[i] == "Nat.factorial"[i]],
        "equalityReflexivity"[1],
        Function[{Typed[j, NonNegativeIntegers], Typed[h, Factorial[j] == "Nat.factorial"[j]]},
            "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, (j + 1) x], h]],
        n
    ]]
];
check[False, "for all n, Factorial[n] == Nat.factorial (n + 1)", "factorialFalse",
    ForAll[{Typed[n, NonNegativeIntegers]}, Factorial[n] == "Nat.factorial"[n + 1]],
    Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, Factorial[i] == "Nat.factorial"[i + 1]],
        "equalityReflexivity"[1],
        Function[{Typed[j, NonNegativeIntegers], Typed[h, Factorial[j] == "Nat.factorial"[j + 1]]},
            "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, (j + 1) x], h]],
        n
    ]]
];
check[True, "for all n, k, Binomial[n, k] == Nat.choose n k", "binomial",
    ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Binomial[n, k] == "Nat.choose"[n, k]],
    Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, ForAll[{Typed[k, NonNegativeIntegers]}, Binomial[i, k] == "Nat.choose"[i, k]]],
        Function[{Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
            Function[{Typed[i, NonNegativeIntegers]}, Binomial[0, i] == "Nat.choose"[0, i]],
            "equalityReflexivity"[1],
            Function[{Typed[j, NonNegativeIntegers], Typed[h, Binomial[0, j] == "Nat.choose"[0, j]]}, "equalityReflexivity"[0]],
            k
        ]],
        Function[{Typed[m, NonNegativeIntegers], Typed[ih, ForAll[{Typed[k, NonNegativeIntegers]}, Binomial[m, k] == "Nat.choose"[m, k]]], Typed[k, NonNegativeIntegers]},
            InductiveRecursor[NonNegativeIntegers][
                Function[{Typed[i, NonNegativeIntegers]}, Binomial[m + 1, i] == "Nat.choose"[m + 1, i]],
                "equalityReflexivity"[1],
                Function[{Typed[j, NonNegativeIntegers], Typed[h, Binomial[m + 1, j] == "Nat.choose"[m + 1, j]]},
                    "equalityTransitivity"[
                        "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, x + Binomial[m, j + 1]], ih[j]],
                        "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, "Nat.choose"[m, j] + x], ih[j + 1]]
                    ]],
                k
            ]],
        n
    ]]
];
check[False, "for all n, k, Binomial[n, k] == Nat.choose k n", "binomialFalse",
    ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Binomial[n, k] == "Nat.choose"[k, n]],
    Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, ForAll[{Typed[k, NonNegativeIntegers]}, Binomial[i, k] == "Nat.choose"[k, i]]],
        Function[{Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
            Function[{Typed[i, NonNegativeIntegers]}, Binomial[0, i] == "Nat.choose"[i, 0]],
            "equalityReflexivity"[1],
            Function[{Typed[j, NonNegativeIntegers], Typed[h, Binomial[0, j] == "Nat.choose"[j, 0]]}, "equalityReflexivity"[0]],
            k
        ]],
        Function[{Typed[m, NonNegativeIntegers], Typed[ih, ForAll[{Typed[k, NonNegativeIntegers]}, Binomial[m, k] == "Nat.choose"[k, m]]], Typed[k, NonNegativeIntegers]},
            InductiveRecursor[NonNegativeIntegers][
                Function[{Typed[i, NonNegativeIntegers]}, Binomial[m + 1, i] == "Nat.choose"[i, m + 1]],
                "equalityReflexivity"[1],
                Function[{Typed[j, NonNegativeIntegers], Typed[h, Binomial[m + 1, j] == "Nat.choose"[j, m + 1]]},
                    "equalityTransitivity"[
                        "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, x + Binomial[m, j + 1]], ih[j]],
                        "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, "Nat.choose"[j, m] + x], ih[j + 1]]
                    ]],
                k
            ]],
        n
    ]]
];
Print[If[$bad === 0, "ALL AS EXPECTED", ToString[$bad] <> " UNEXPECTED"]];
Exit[Min[$bad, 1]]
