(* wolframscript -f Dictionary.wls slice.wxf ops.wxf : the evidence for reading Lean's core as the Prelude's constants, as
   OverNumberTheory.wls does. An import skips a constant the base has, so every skipped one is checked here:
   1. the dictionary is injective, and no other name of the slice is a name of the base;
   2. each skipped constant has the kind, type, universe parameters and constructors Lean gives it, up to bound names;
   3. a skipped definition with another body than Lean's is proved equal to Lean's, in a store that has both: ops.wxf is
      the slice of those definitions, imported with the types and constructors renamed and the definitions not.
   A proof-carrying slice skips more names than its statements do: check a slice of the names it has of the dictionary
   (leanexport slice --axiomatize-theorems @names), as for the 61 of PureMathBridge's CompositionCount and the 57 of
   its MultisetCoefficient. The importer itself refuses any other name the base has. *)
Scan[PacletDirectoryLoad, {Environment["TYPETHEORY_DIR"], Environment["LEANLINK_DIR"]}];
Needs["WolframInstitute`TypeTheory`"]; Needs["Wolfram`LeanLink`"];
Get[Wolfram`LeanLink`Private`$typeTheoryTranslationFile];

record = WolframInstitute`TypeTheory`PackageScope`constantRecord;
base = TypeTheoryEnvironment["NumberTheory"];
{slice, ops} = BinaryDeserialize[ReadByteArray[#]]& /@ Take[$ScriptCommandLine, -2];
names = KeySelect[Wolfram`LeanLink`Private`$libraryLeanNames, Function[key, Replace[key, HoldComplete[name_] :> KeyExistsQ[base, name]]]];
$bad = 0;
report[good_, text__] := (If[! TrueQ[good], $bad++]; Print[If[TrueQ[good], "ok       ", "PROBLEM  "], text]);

import[s_, aliases_, over_] := Block[{Wolfram`LeanLink`Private`$goalAliases = aliases, Wolfram`LeanLink`Private`$goalNatRoles = Keys[Information[base, "NaturalNumbers"]["Operations"]]},
    Wolfram`LeanLink`Private`importExportSlice[s, over]
];
aliases = Association[KeyValueMap[Function[{key, lean}, lean -> key], names]];
report[Length[aliases] === Length[names], "injective: ", Length[names], " Prelude constants, ", Length[aliases], " Lean names"];

native = Wolfram`LeanLink`Private`importExportSlice[slice];
If[! MatchQ[native, TypeTheoryEnvironment[_Symbol]], Print["FAILED ", native]; Exit[3]];
held[name_] := HoldComplete[name];
leanKeys = held /@ Keys[native];
leanKey[lean_String] := If[StringEndsQ[lean, ".rec"], With[{type = StringDrop[lean, -4]}, HoldComplete[InductiveRecursor[type]]], HoldComplete[lean]];
mapping = Select[AssociationThread[leanKey /@ Keys[aliases], Values[aliases]], True&] // KeySelect[MemberQ[leanKeys, #]&];
collisions = Select[Complement[leanKeys, Keys[mapping]], Function[key, Replace[key, HoldComplete[name_] :> KeyExistsQ[base, name]]]];
report[collisions === {}, "names of the slice that are also the base's and are not in the dictionary: ", collisions];

(* a core term up to the names and the display marks of its binders, its universe parameters by position *)
p = "WolframInstitute`TypeTheory`PackageScope`";
{function, lambda, constant, level} = Symbol[p <> #]& /@ {"dependentFunctionType", "lambdaAbstraction", "constantReference", "levelParameter"};
plain[term_, parameters_, map_] := term /. {constant[key_, levels_] :> With[{to = Lookup[map, Key[key], key]}, constant[to, levels] /; True]} /.
    Thread[(level /@ parameters) -> Table[level[i], {i, Length[parameters]}]] //. {(h : function | lambda)[_HoldComplete, rest__, "Explicit" | "Implicit" | "StrictImplicit" | "InstanceImplicit"] :> h[rest]};
constructors[r_, map_] := Replace[Lookup[r, "Constructors", {}], key_HoldComplete :> Lookup[map, Key[key], key], {1}];
rows = KeyValueMap[
    Function[{lean, key}, With[{a = record[native, lean], b = record[base, key]},
        {
            lean, key, a["Kind"], b["Kind"],
            Length[a["UniverseParameters"]] === Length[b["UniverseParameters"]] && plain[a["Type"], a["UniverseParameters"], mapping] === plain[b["Type"], b["UniverseParameters"], <||>],
            constructors[a, mapping] === constructors[b, <||>],
            KeyExistsQ[a, "Value"] && KeyExistsQ[b, "Value"] && plain[a["Value"], a["UniverseParameters"], mapping] === plain[b["Value"], b["UniverseParameters"], <||>]
        }
    ]],
    mapping
];
(* the comparison must be able to fail: with successor and zero exchanged in the dictionary, Nat's recursor differs *)
report[
    With[{a = record[native, HoldComplete[InductiveRecursor["Nat"]]], b = record[base, HoldComplete[InductiveRecursor[NonNegativeIntegers]]],
        wrong = Join[mapping, <|HoldComplete["Nat.zero"] -> HoldComplete["successor"], HoldComplete["Nat.succ"] -> HoldComplete["zero"]|>]},
        plain[a["Type"], a["UniverseParameters"], wrong] =!= plain[b["Type"], b["UniverseParameters"], <||>]
    ],
    "a wrong dictionary is told apart"
];
Print[Length[rows], " skipped constants: ", Counts[rows[[All, 3]]]];
Scan[Function[row, report[False, "type or constructors differ: ", row]], Select[rows, ! (#[[5]] && #[[6]])&]];
Scan[Function[row, If[row[[3]] === "Definition" || row[[4]] === "Definition" || row[[3]] =!= row[[4]], Print["         ", row[[1]], " ~ ", row[[2]], "  ", row[[3]], "/", row[[4]], If[row[[7]], "  same body", "  another body"]]]], rows];

(* === the definitions === *)
definitions = {"Nat.add", "Nat.mul", "Nat.pow", "Nat.sub", "Nat.pred", "Bool.and", "Bool.or", "Bool.not", "Not", "Nat.ble", "Nat.beq"};
report[SubsetQ[definitions, First /@ Select[rows, #[[4]] === "Definition"&][[All, 1]]], "every skipped definition is among those proved below"];
both = import[ops, KeyDrop[aliases, definitions], base];
If[! MatchQ[both, TypeTheoryEnvironment[_Symbol]], Print["FAILED ", both]; Exit[3]];
report[AllTrue[definitions, Function[name, KeyExistsQ[both, name]]], "the store has Lean's own ", definitions];
SetAttributes[prove, HoldRest];
prove[name_, statement_, proof_] := With[{r = Quiet[TypeTheoryEnvironment[both, {TypeTheoryTheorem[name, statement, proof]}]]},
    If[ MatchQ[r, TypeTheoryEnvironment[_Symbol]] && KeyExistsQ[r, name],
        both = r; report[TypeTheoryAxiomClosure[TypeTheoryTerm[name, r]] === <||>, name, " for all arguments, no axioms"],
        report[False, name, ": ", First[r], " ", StringTake[r["Message"], UpTo[300]]]
    ]
];
prove["add", ForAll[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, "Nat.add"[m, n] == m + n],
    Function[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, "Nat.add"[m, i] == m + i], "equalityReflexivity"[m],
        Function[{Typed[j, NonNegativeIntegers], Typed[h, "Nat.add"[m, j] == m + j]}, "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, "successor"[x]], h]], n]]];
prove["mul", ForAll[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, "Nat.mul"[m, n] == m n],
    Function[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, "Nat.mul"[m, i] == m i], "equalityReflexivity"[0],
        Function[{Typed[j, NonNegativeIntegers], Typed[h, "Nat.mul"[m, j] == m j]},
            "equalityTransitivity"["add"["Nat.mul"[m, j], m], "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, x + m], h]]], n]]];
prove["pow", ForAll[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, "Nat.pow"[m, n] == m^n],
    Function[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, "Nat.pow"[m, i] == m^i], "equalityReflexivity"[1],
        Function[{Typed[j, NonNegativeIntegers], Typed[h, "Nat.pow"[m, j] == m^j]},
            "equalityTransitivity"["mul"["Nat.pow"[m, j], m], "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, x m], h]]], n]]];
prove["pred", ForAll[{Typed[n, NonNegativeIntegers]}, "Nat.pred"[n] == NaturalNumberPredecessor[n]],
    Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, "Nat.pred"[i] == NaturalNumberPredecessor[i]], "equalityReflexivity"[0],
        Function[{Typed[j, NonNegativeIntegers], Typed[h, "Nat.pred"[j] == NaturalNumberPredecessor[j]]}, "equalityReflexivity"[j]], n]]];
prove["sub", ForAll[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, "Nat.sub"[m, n] == Subtract[m, n]],
    Function[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, "Nat.sub"[m, i] == Subtract[m, i]], "equalityReflexivity"[m],
        Function[{Typed[j, NonNegativeIntegers], Typed[h, "Nat.sub"[m, j] == Subtract[m, j]]},
            "equalityTransitivity"["pred"["Nat.sub"[m, j]], "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, NaturalNumberPredecessor[x]], h]]], n]]];
prove["notAgrees", ForAll[{Typed[a, Booleans]}, "Bool.not"[a] == "not"[a]],
    Function[{Typed[a, Booleans]}, InductiveRecursor[Booleans][Function[{Typed[i, Booleans]}, "Bool.not"[i] == "not"[i]], "equalityReflexivity"["true"], "equalityReflexivity"["false"], a]]];
prove["NotAgrees", ForAll[{Typed[a, TypeUniverse[0]]}, "Not"[a] == Not[a]], Function[{Typed[a, TypeUniverse[0]]}, "equalityReflexivity"[Not[a]]]];
Scan[
    Function[pair, With[{name = pair[[1]], lean = pair[[2]], own = pair[[3]]},
        prove[name, ForAll[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, lean[m, n] == own[m, n]],
            Function[{Typed[m, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
                Function[{Typed[i, NonNegativeIntegers]}, ForAll[{Typed[n, NonNegativeIntegers]}, lean[i, n] == own[i, n]]],
                Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
                    Function[{Typed[k, NonNegativeIntegers]}, lean[0, k] == own[0, k]], "equalityReflexivity"[own[0, 0]],
                    Function[{Typed[k, NonNegativeIntegers], Typed[h, lean[0, k] == own[0, k]]}, "equalityReflexivity"[own[0, k + 1]]], n]],
                Function[{Typed[i, NonNegativeIntegers], Typed[ih, ForAll[{Typed[n, NonNegativeIntegers]}, lean[i, n] == own[i, n]]], Typed[n, NonNegativeIntegers]},
                    InductiveRecursor[NonNegativeIntegers][
                        Function[{Typed[k, NonNegativeIntegers]}, lean[i + 1, k] == own[i + 1, k]], "equalityReflexivity"[own[i + 1, 0]],
                        Function[{Typed[k, NonNegativeIntegers], Typed[h, lean[i + 1, k] == own[i + 1, k]]}, ih[k]], n]],
                m]]]
    ]],
    {{"lessEqualAgrees", "Nat.ble", "lessEqual"}, {"equalAgrees", "Nat.beq", "equal"}}
];
(* Lean decides on the first argument; the second is split too, for a body that decides on it *)
Scan[
    Function[pair, With[{name = pair[[1]], lean = pair[[2]], own = pair[[3]]},
        prove[name, ForAll[{Typed[a, Booleans], Typed[b, Booleans]}, lean[a, b] == own[a, b]],
            Function[{Typed[a, Booleans], Typed[b, Booleans]}, InductiveRecursor[Booleans][
                Function[{Typed[i, Booleans]}, lean[i, b] == own[i, b]],
                InductiveRecursor[Booleans][Function[{Typed[j, Booleans]}, lean["false", j] == own["false", j]], "equalityReflexivity"[own["false", "false"]], "equalityReflexivity"[own["false", "true"]], b],
                InductiveRecursor[Booleans][Function[{Typed[j, Booleans]}, lean["true", j] == own["true", j]], "equalityReflexivity"[own["true", "false"]], "equalityReflexivity"[own["true", "true"]], b],
                a]]]
    ]],
    {{"and", "Bool.and", "and"}, {"or", "Bool.or", "or"}} /. {{n_, l_, o_} :> {n <> "Agrees", l, o}}
];
Print[If[$bad === 0, "DICTIONARY OK", ToString[$bad] <> " PROBLEMS"]];
Exit[Min[$bad, 1]]
