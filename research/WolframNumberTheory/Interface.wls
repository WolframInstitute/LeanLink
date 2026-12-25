(* wolframscript -f Interface.wls slice.wxf : Wolfram's symbols over the wrappers, in a TypeTheory store that has Lean's
   constants and no Prelude. TYPETHEORY_DIR and LEANLINK_DIR name the paclet folders. The slice is leanexport's, of the
   wrappers, their Decidable instances and of_decide_eq_true. *)
Scan[PacletDirectoryLoad, {Environment["TYPETHEORY_DIR"], Environment["LEANLINK_DIR"]}];
Needs["WolframInstitute`TypeTheory`"]; Needs["Wolfram`LeanLink`"];
Get[Wolfram`LeanLink`Private`$typeTheoryTranslationFile];
{t, env} = AbsoluteTiming[Wolfram`LeanLink`Private`importExportSlice[Last[$ScriptCommandLine]]];
Print["import ", Round[t, 0.1], " s: ", Head[env], " ", Wolfram`LeanLink`Private`$lastImportTimings];
If[Head[env] =!= TypeTheoryEnvironment, Print[env["Message"] // StringTake[#, UpTo[1500]] &]; Print[Short[InputForm[env], 10]]; Exit[3]];
Print[Length[env], " constants ", Information[env, "Kinds"], " compiled ", TrueQ[WolframInstitute`TypeTheory`PackageScope`compiledKernelAvailableQ[]]];
SetTypeTheoryEnvironment[env];

show[x_] := StringTake[StringReplace[ToString[x /. f_Failure :> f["Message"], InputForm], ", TypeTheoryEnvironment[" ~~ Shortest[__] ~~ "]" -> ""], UpTo[420]];
names = {EulerPhi, GCD, Binomial, PrimeQ, DivisorSigma, MoebiusMu, JacobiSymbol, SquareFreeQ};
layer = Join[
    {
        TypeTheoryDefinition[Equal, Function[{TypedImplicit[\[Alpha], TypeUniverse[\[FormalU]]], Typed[x, \[Alpha]], Typed[y, \[Alpha]]}, "Eq"[x, y]]],
        TypeTheoryDefinition["integerOfNat", Typed[Function[{Typed[n, "Nat"]}, "Int.ofNat"[n]], TypeSpecifier[{"Nat"} -> "Int"]], "Coercion" -> True]
    },
    Function[f, With[{m = "WolframLanguage." <> SymbolName[f]}, TypeTheoryDefinition[f, m]]] /@ names
];
wl = Fold[Function[{e, d}, With[{r = TypeTheoryEnvironment[e, {d}]}, If[FailureQ[r], Print["REFUSED ", show[d], " : ", show[r]]; e, r]]], env, layer];
SetTypeTheoryEnvironment[wl];
SetAttributes[try, HoldAll];
try[label_, e_] := Module[{r}, {t, r} = AbsoluteTiming[TimeConstrained[Quiet[e], 15, "TIMEOUT"]]; Print[label, "  ->  ", show[r], "  (", Round[t, 0.01], " s)"]];
ok[p_TypeTheoryProof] := "PROVED " <> ToString[p["Complete"]]; ok[x_] := x;

try["type of EulerPhi[30] == 8", TypeTheoryType[TypeTheoryTerm[EulerPhi[30] == 8]]];
try["whnf of it", WeakHeadNormalForm[TypeTheoryTerm[EulerPhi[30] == 8]]];
try["env + theorem phi30", Head[TypeTheoryEnvironment[wl, {TypeTheoryTheorem["phi30", EulerPhi[30] == 8, "Eq.refl"[8]]}]]];
try["env + FALSE theorem", TypeTheoryEnvironment[wl, {TypeTheoryTheorem["bad", EulerPhi[30] == 9, "Eq.refl"[9]]}]];
try["JacobiSymbol[2, 15]", NormalForm[TypeTheoryTerm[JacobiSymbol[2, 15]]]];
try["JacobiSymbol[2, 15] == 1", Head[TypeTheoryEnvironment[wl, {TypeTheoryTheorem["j", JacobiSymbol[2, 15] == 1, "Eq.refl"[JacobiSymbol[2, 15]]]}]]];
try["1 == JacobiSymbol[2, 15]", Head[TypeTheoryEnvironment[wl, {TypeTheoryTheorem["j2", 1 == JacobiSymbol[2, 15], "Eq.refl"[JacobiSymbol[2, 15]]]}]]];
try["JacobiSymbol[-1, 3]", NormalForm[TypeTheoryTerm[JacobiSymbol[-1, 3]]]];
try["PrimeQ[13] by its decision", Head[TypeTheoryEnvironment[wl, {TypeTheoryTheorem["p13", PrimeQ[13], "of_decide_eq_true"["Eq.refl"["Bool.true"]]]}]]];
try["PrimeQ[13], explicit", Head[TypeTheoryEnvironment[wl, {TypeTheoryTheorem["p13", PrimeQ[13], TypeHint["of_decide_eq_true", ForAll[{Typed[h, "Eq"["Decidable.decide"["WolframLanguage.PrimeQ"[13], "WolframLanguage.instDecidablePrimeQ"[13]], "Bool.true"]]}, PrimeQ[13]]]["Eq.refl"["Bool.true"]]]}]]];
Print["MB ", Round[MaxMemoryUsed[]/1024.^2]]
