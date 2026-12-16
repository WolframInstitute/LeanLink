(* ::Package:: *)

(* Elaborate a user-supplied tactic script against a fresh TypeTheory goal.
   Only the statement and its prerequisites go to Lean. The local axiom is
   a printer input, never a premise in either proof environment. *)

(* An exercise starts with the statement alone. The native call reads
   only ConstantInfo.type and the declaration's level parameters. A batch
   of goals shares a checked environment excluding every answer. *)
statementInfo[handle_, name_] := Block[{data},
    If[! MatchQ[$getStatementFn, _LibraryFunction], bridgeFailure["StatementUnavailable", "The installed LeanLink library does not support statement import.", {}]];
    data = Quiet[decodeWXF[$getStatementFn[handle, name]]];
    If[ ! MatchQ[data, KeyValuePattern[{"Kind" -> _String, "Universes" -> {___String}, "Constants" -> {___String}, "Type" -> LeanShared[{__}]}]],
        bridgeFailure["UnknownConstant", "Lean has no statement for `1`.", {name}]
    ];
    If[! MemberQ[{"theorem", "axiom"}, data["Kind"]], bridgeFailure["TheoremExpected", "Expected a theorem or an axiom at `1`.", {name}]];
    data
]

withheldGoals[TypeTheoryProof[data_Association], names_List] := Construct[TypeTheoryProof, Append[data, "LeanLinkTargets" -> names]]

statementProof[seed_, info_, targets_] := Block[{type = sharedCore[First[info["Type"]]], verified},
    verified = WolframInstitute`TypeTheory`PackageScope`catchKernelFailure[WolframInstitute`TypeTheory`PackageScope`withKernelCaches[WolframInstitute`TypeTheory`PackageScope`propositionQ[seed, <||>, type]]];
    If[! TrueQ[verified], bridgeFailure["TheoremExpected", "The declaration does not state a proposition in this TypeTheory environment.", {}]];
    withheldGoals[initialReplay[seed, type, info["Universes"]], targets]
]

statementGoals[handle_, names_List, base_] := catchBridgeFailure @ Block[{targets = DeleteDuplicates[names], statements, roots, cone, seed, shared, $goalAliases = None, $goalUniverses = None},
    If[! liveEnvironmentQ[handle], bridgeFailure["NoHandle", "Opening a goal needs a live Lean environment.", {}]];
    If[! AllTrue[targets, traceTheoremNameQ], bridgeFailure["InvalidTheorem", "Give nonempty Lean theorem names.", {}]];
    If[! MatchQ[base, Automatic | TypeTheoryEnvironment[_Symbol]], bridgeFailure["InvalidEnvironment", "Give a TypeTheory environment or Automatic.", {}]];
    If[base =!= Automatic && AnyTrue[targets, KeyExistsQ[base, #]&], bridgeFailure["TacticTargetPresent", "The initial environment already contains a requested theorem.", {}]];
    statements = AssociationMap[statementInfo[handle, #]&, targets];
    roots = Union[Catenate[#["Constants"]& /@ Values[statements]]];
    If[Intersection[targets, roots] =!= {}, bridgeFailure["TacticTargetPresent", "A statement refers to a withheld theorem.", {}]];
    withImportState[
        handle
        ,
        cone = If[roots === {}, {}, bridgeCone[roots]];
        If[ base =!= Automatic,
            shared = Select[cone, KeyExistsQ[base, constantName[#]]&];
            If[shared =!= {}, checkReplayContext[base, replayDependencies[Automatic, shared, targets]]]
        ];
        seed = checkedReplayDependencies[base, cone, targets];
        Map[statementProof[seed, #, targets]&, statements]
    ]
]

goalExportNames[needed_, prelude_] := Block[{declared, names, printed, shadowed},
    declared = WolframInstitute`TypeTheory`PackageScope`environmentNames[$environment];
    names = KeyTake[Join[$preludeLeanNames, $tacticPreludeNames], declared];
    shadowed = Select[Keys[names], ! WolframInstitute`TypeTheory`PackageScope`constantDeclaredQ[prelude, #] || ! sameReplayDependencyQ[$environment, prelude, #]&];
    names = KeyDrop[names, shadowed];
    printed = Select[declared, MemberQ[needed, ownerKey[#]] && # =!= HoldComplete[LeanLinkGoalProbe]&];
    Association[Join[KeyValueMap[Function[{k, v}, v -> k], names], Function[k, leanName[k] -> k] /@ printed]]
]

goalIncludes[env_, include_List] := Block[{index, keys},
    keys = WolframInstitute`TypeTheory`PackageScope`environmentNames[env];
    index = AssociationThread[keys, Range[Length[keys]]];
    Function[name, Lookup[index, HoldComplete[name], bridgeFailure["UnknownConstant", "The requested premise `1` is absent.", {name}]]] /@ DeleteDuplicates[include]
]

goalIncludes[_, _] := bridgeFailure["TacticPremises", "Give a list of premise names with the Include option.", {}]

goalHeader[data_, name_String] := Block[{env = data["Environment"], printer, text, parts, keys, selected, $renderGoal = True},
    If[KeyExistsQ[env, name], bridgeFailure["TacticTargetPresent", "The goal name `1` is already in use.", {name}]];
    checkLeanRules[env];
    printer = TypeTheoryEnvironment[env, {Construct[TypeTheoryAxiom, LeanLinkGoalProbe, data["Statement"], "UniverseParameters" -> (First /@ data["UniverseParameters"])]}];
    If[! MatchQ[printer, TypeTheoryEnvironment[_Symbol]], bridgeFailure["TacticStatement", "Cannot declare the supplied goal in its environment.", {}]];
    keys = WolframInstitute`TypeTheory`PackageScope`environmentNames[env];
    selected = Lookup[data, "Included", {}];
    If[ ! ListQ[selected] || ! AllTrue[selected, IntegerQ[#] && Between[#, {1, Length[keys]}]&] || ! DuplicateFreeQ[selected],
        bridgeFailure["TacticPremises", "The premise list does not match the initial goal environment.", {}]
    ];
    text = Block[{$stepTelescope = If[FreeQ[data["Statement"], _WolframInstitute`TypeTheory`PackageScope`localDefinition], None, data["Statement"]]},
        TypeTheoryToLean[printer, Append[First /@ keys[[selected]], LeanLinkGoalProbe]]
    ];
    If[FailureQ[text], Throw[text, $bridgeTag]];
    parts = If[StringQ[text], StringSplit[text, "\n\naxiom TypeTheory.LeanLinkGoalProbe"], {}];
    If[! MatchQ[parts, {_String, _String}] || ! AssociationQ[$goalAliases], bridgeFailure["TacticStatement", "Cannot write this TypeTheory statement in Lean.", {}]];
    If[TrueQ[$interactiveHeader], Return[<|"Preamble" -> First[parts], "Type" -> StringTrim[Last[StringSplit[Last[parts], " : ", 2]]]|>, Block]];
    First[parts] <> "\n\ntheorem " <> name <> StringReplace[Last[parts], ("\n" ~~ EndOfString) -> ""] <> " := "
]

(* A remembered script can originate only in an explicit call in this
   kernel. An annotation in a .tte never authorizes executing its text. *)
$goalSources = <||>

rememberGoalSource[source_String] := Block[{key = Hash[source, "SHA256", "HexString"]},
    If[ StringLength[source] <= 2^20,
        KeyDropFrom[$goalSources, key];
        AssociateTo[$goalSources, key -> source];
        If[Length[$goalSources] > 16, $goalSources = Rest[$goalSources]]
    ]
]

compileGoal[None, source_] := LeanImportString[source]

compileGoal[context_LeanEnvironment, source_] := LeanImportString[context, source]

goalImports[None] := ""

goalImports[context_LeanEnvironment] := Block[{h = extractHandle[context], modules},
    If[! liveEnvironmentQ[h], bridgeFailure["NoHandle", "Supply a live Lean environment.", {}]];
    modules = handleInfo[h, "Imports"];
    StringRiffle[("import " <> #&) /@ modules, "\n"] <> "\n"
]

(* Consecutive goals often share a large import. Only cache a reference
   built from scratch on this handle. It is never the user's environment.
   The caller still compares every declaration, including theorem axioms.
   A changed handle, aliases or an unrelated cone starts a new check. *)
$stepReferenceOwner = None

goalReference[overlap_, name_] := Block[{base = Automatic, prior, reference},
    If[$goalAliases =!= <||> || ! liveEnvironmentQ[$handle], Return[checkedReplayDependencies[If[KeyExistsQ[$goalAliases, "Nat"], TypeTheoryEnvironment["Prelude"], Automatic], overlap, {name}], Block]];
    prior = handleInfo[$handle, "GoalReference"];
    If[MatchQ[prior, {_List, TypeTheoryEnvironment[_Symbol]}] && SubsetQ[overlap, First[prior]], base = Last[prior]];
    reference = checkedReplayDependencies[base, overlap, {name}];
    If[ Length[reference] <= 25000,
        If[liveEnvironmentQ[$stepReferenceOwner] && $stepReferenceOwner =!= $handle, $handleSource[$stepReferenceOwner] = KeyDrop[$handleSource[$stepReferenceOwner], "GoalReference"]];
        $stepReferenceOwner = $handle;
        $handleSource[$handle, "GoalReference"] = {overlap, reference}
    ];
    reference
]

goalDependencySeed[env_, cone_, name_, targets_ : {}] := Block[{shared, shadow, known, $goalNatRoles = {}},
    If[ ! MatchQ[targets, {___String}] || Intersection[targets, cone] =!= {} || AnyTrue[targets, KeyExistsQ[env, #]&],
        bridgeFailure["TacticTargetPresent", "The proposed proof depends on a theorem whose statement was opened as a goal.", {}]
    ];
    If[KeyExistsQ[$goalAliases, "Nat"] && natOperationsQ[], $goalNatRoles = Keys[Information[env, "NaturalNumbers"]["Operations"]]];
    (* A pre-existing Lean-named declaration cannot silently supply an
       assumption for a newly imported dependency. Generated declarations
       and prelude aliases have already been checked by the header writer. *)
    known = Keys[$goalAliases];
    shared = Select[Complement[cone, known], KeyExistsQ[env, constantName[#]]&];
    If[ shared =!= {},
        (* The comparison must start with the same natural number type.
           A direct Lean import registers "Nat" in the empty environment.
           Only a goal using the prelude aliases starts with its Nat. *)
        shadow = goalReference[bridgeCone[shared], name];
        checkReplayContext[env, shadow]
    ];
    checkedReplayDependencies[env, cone, {name}]
]

checkGoalProof[data_, name_, method_, lean_, issued_, setup_] := Block[{h = extractHandle[lean], $replayModuleChecks = <||>, $environmentTerms = First[lean], term, module, captured, trace, source, remaining, levels, seed, replay, checked, cone, goal},
    term = checkedLeanTheorem[lean, name];
    module = term["Module"];
    If[! MemberQ[handleInfo[h, "Imports"], module], bridgeFailure["TacticTargetPresent", "The current module does not declare `1`.", {name}]];
    captured = captureTheorems[h, module, {name}, setup];
    trace = captured["Proofs"][name];
    source = captured["Source"];
    If[source =!= issued, bridgeFailure["TacticSourceChanged", "The compiled goal differs from its proposed source.", {}]];
    remaining = Drop[ToCharacterCode[source, "UTF-8"], Last[trace["commandSpan"]]];
    If[StringTrim[FromCharacterCode[remaining, "UTF-8"]] =!= "", bridgeFailure["TacticExtraCommands", "Supply only the proof of the requested goal.", {}]];
    levels = data["UniverseParameters"];
    If[Length[trace["universes"]] =!= Length[levels], bridgeFailure["TacticStatement", "The number of universe parameters changed.", {}]];
    withImportState[
        h
        ,
        cone = bridgeCone[replayConstants[trace]];
        seed = goalDependencySeed[data["Environment"], cone, name, Lookup[data, "LeanLinkTargets", {}]];
        replay = Block[{$goalUniverses = AssociationThread[trace["universes"], levels], $coreTerms = <||>},
            prepareReplay[seed, trace, term, method, source, data]
        ];
        goal = <|"Declarations" -> Length[Normal[data["Environment"]]], "Constants" -> Length[data["Environment"]], "Included" -> Lookup[data, "Included", {}]|>;
        replay["Annotation", "LeanLink", "Goal"] = Join[goal, KeyTake[data, "LeanLinkTargets"]];
        checked = declareReplays[replay["Proof"]["Environment"], <|name -> replay|>];
        Join[replay, <|"Environment" -> checked, "LeanSource" -> source|>]
    ]
]

(* A sequence chosen by the caller, including a LeanState's successful
   commands, can be checked as one by block on older TypeTheory versions.
   Indent the individual lines so a nested case stays inside its command. *)
goalCommands[LeanTactic[items_List]] := Flatten[goalCommands /@ items]

goalCommands[text_String] := {text}

goalCommands[tactic : LeanTactic[_String, ___]] := Block[{source = tacticSource[tactic]},
    If[StringQ[source], {StringTrim[source]}, {$Failed}]
]

goalCommands[_] := {$Failed}

LeanTacticReplay[proof_TypeTheoryProof, tactics_LeanTactic, options___Rule] := catchBridgeFailure @ Block[{commands = goalCommands[tactics]},
    If[! MatchQ[commands, {__String}] || AnyTrue[commands, StringTrim[#] === ""&], bridgeFailure["LeanTacticSyntax", "Supply one or more Lean tactics.", {}]];
    LeanTacticReplay[proof, "by\n  " <> StringReplace[StringRiffle[commands, "\n"], "\n" -> "\n  "], options]
]

LeanTacticReplay[proof_TypeTheoryProof, script_String, OptionsPattern[{"Name" -> "TypeTheory.LeanLinkGoal", "Include" -> {}, "LeanEnvironment" -> None, "ModuleSetup" -> None, Method -> Automatic}]] := catchBridgeFailure @
    Block[{data = tacticProofData[proof], name = OptionValue["Name"], context = OptionValue["LeanEnvironment"], method = OptionValue[Method], $goalAliases, header, source, body, lean, result, imports},
        If[ ! AssociationQ[data] || data["Tactics"] =!= {} || data["Goals"] =!= {data["Root"]} || data["Assignments"] =!= <||>,
            bridgeFailure["FreshTacticGoal", "Give a TypeTheory proof with its original goal still open and no recorded tactics.", {}]
        ];
        If[! StringQ[name] || ! StringMatchQ[name, $leanTacticName], bridgeFailure["InvalidTheorem", "Give a Lean identifier for the theorem name.", {}]];
        If[! MatchQ[context, None | _LeanEnvironment], bridgeFailure["InvalidLeanEnvironment", "Give a live Lean environment or None.", {}]];
        If[! MemberQ[{Automatic, "Refine", "StepLemmas"}, method], bridgeFailure["InvalidReplayMethod", "Choose Automatic, \"Refine\" or \"StepLemmas\".", {}]];
        body = StringTrim[StringReplace[script, {"\r\n" -> "\n", "\r" -> "\n"}]];
        If[! StringMatchQ[body, "by" ~~ Whitespace ~~ __], bridgeFailure["LeanByExpected", "Supply a Lean proof beginning with by.", {}]];
        data["Included"] = goalIncludes[data["Environment"], OptionValue["Include"]];
        imports = goalImports[context];
        header = goalHeader[data, name];
        source = header <> body <> "\n";
        lean = compileGoal[context, source];
        If[! MatchQ[lean, _LeanEnvironment], bridgeFailure["LeanGoalCheck", "Lean rejected the tactic script for `1`.", {name}]];
        WithCleanup[
            result = checkGoalProof[data, name, method, lean, imports <> source, OptionValue["ModuleSetup"]];
            rememberGoalSource[result["LeanSource"]];
            result
            ,
            LeanFreeEnvironment[lean]
        ]
    ]

(* Normal supplies the declaration order, registrations and options, but
   reading its surface notation back can erase a binder name or expand a
   let. Keep the actual core terms of the imported Lean declarations.
   The environment constructor checks them again, including every member
   and constructor of a mutually inductive block. *)
goalCoreTypes[env_, entries_List] := Function[entry, First[entry] -> replayRecord[env, First[entry]]["Type"]] /@ entries

goalCoreDeclaration[env_, decl : TypeTheoryAxiom[name_String, _, ___]] := ReplacePart[decl, 2 -> replayRecord[env, name]["Type"]]

goalCoreDeclaration[env_, decl : TypeTheoryTheorem[name_String, _, _, ___]] := With[{record = replayRecord[env, name]},
    ReplacePart[decl, {2 -> record["Type"], 3 -> record["Value"]}]
]

goalCoreDeclaration[env_, decl : TypeTheoryDefinition[name_String, Typed[_, _], ___]] := With[{record = replayRecord[env, name]},
    ReplacePart[decl, {{2, 1} -> record["Value"], {2, 2} -> record["Type"]}]
]

goalCoreDeclaration[env_, decl : TypeTheoryInductiveType[name_String, _, cons : {Rule[_String, _]...}, ___]] := ReplacePart[decl, {2 -> replayRecord[env, name]["Type"], 3 -> goalCoreTypes[env, cons]}]

goalCoreDeclaration[env_, decl : TypeTheoryInductiveType[types : {Rule[_String, _]..}, cons : {Rule[_String, _]...}, ___]] := ReplacePart[
    decl,
    {1 -> goalCoreTypes[env, types], 2 -> goalCoreTypes[env, cons]}
]

goalCoreDeclaration[_, decl_] := decl

(* Rebuild only the declarations that were available before the script
   introduced dependencies. Never extract the tactic code from the archive. *)
goalPrefix[env_, info_] := Block[{declarations, count, seed, standard, prefix, prelude},
    count = Lookup[info, "Declarations", None];
    declarations = Normal[env];
    If[! ListQ[declarations] || ! IntegerQ[count] || ! Between[count, {0, Length[declarations] - 1}], bridgeFailure["TacticOriginRequired", "The initial goal environment is missing.", {}]];
    prefix = Take[declarations, count];
    prelude = TypeTheoryEnvironment["Prelude"];
    standard = Normal[prelude];
    If[ Length[prefix] >= Length[standard] && Take[prefix, Length[standard]] === standard,
        seed = prelude;
        prefix = Drop[prefix, Length[standard]]
        ,
        seed = TypeTheoryEnvironment[]
    ];
    If[prefix =!= {}, seed = TypeTheoryEnvironment[seed, goalCoreDeclaration[env, #]& /@ prefix, Sequence @@ batchOptions[]]];
    If[! MatchQ[seed, TypeTheoryEnvironment[_Symbol]] || Length[seed] =!= info["Constants"], bridgeFailure["TacticOriginRequired", "The declarations before this proof could not be reconstructed.", {}]];
    seed
]

goalOriginal[None, _, digest_] := Lookup[$goalSources, digest, None]

goalOriginal[lean_LeanEnvironment, name_, digest_] := Block[{h = extractHandle[lean], module},
    If[! liveEnvironmentQ[h], bridgeFailure["NoHandle", "The Lean environment has been released.", {}]];
    module = If[KeyExistsQ[lean, name], lean[name]["Module"], None];
    If[StringQ[module], replaySource[h, module], goalOriginal[None, name, digest]]
]

recompileGoal[None, text_] := LeanImportString[text]

recompileGoal[context_LeanEnvironment, text_] := Block[{h = extractHandle[context]},
    Block[{$leanImportSearchPath = handleInfo[h, "SearchPath"]},
        LeanImportString[text, "ProjectDir" -> Replace[handleInfo[h, "ProjectDir"], None -> Automatic]]
    ]
]

exportGoalProof[env_, name_, origin_, context_] := Block[{$goalAliases, source, base, data, header, lean, fresh, record, rules, result, digest = origin["SourceHash"]},
    checkLeanRules[env];
    If[ ! StringQ[digest] || ! AssociationQ[origin["Goal"]] || ! MemberQ[{"StepLemmas", "Refine"}, origin["Method"]],
        bridgeFailure["TacticReadbackMismatch", "The goal metadata of `1` is incomplete.", {name}]
    ];
    source = goalOriginal[context, name, digest];
    If[! StringQ[source], bridgeFailure["TacticOriginRequired", "Supply the live Lean environment obtained from the original LeanSource.", {}]];
    If[Hash[source, "SHA256", "HexString"] =!= digest, bridgeFailure["TacticSourceChanged", "The script of `1` has changed.", {name}]];
    base = goalPrefix[env, origin["Goal"]];
    record = replayRecord[env, name];
    data = <|"Environment" -> base, "Statement" -> record["Type"], "UniverseParameters" -> record["UniverseParameters"], "Included" -> Lookup[origin["Goal"], "Included", {}]|>;
    data = Join[data, KeyTake[origin["Goal"], "LeanLinkTargets"]];
    header = goalHeader[data, name];
    If[! StringContainsQ[source, header], bridgeFailure["TacticStatement", "The expected statement of `1` has changed.", {name}]];
    lean = recompileGoal[context, source];
    If[! MatchQ[lean, _LeanEnvironment], bridgeFailure["LeanTacticExportCheck", "Lean rejected the exported goal proof.", {}]];
    WithCleanup[
        result = checkGoalProof[data, name, origin["Method"], lean, source, None];
        fresh = result["Environment"];
        rules = Cases[result["Steps"], row_Association /; KeyExistsQ[row, "Lemma"] :> row["Lemma"]];
        If[! AllTrue[Prepend[rules, name], sameReplayRecordQ[env, fresh, #]&], bridgeFailure["TacticReadbackMismatch", "The recorded proof of `1` differs from the checked script.", {name}]];
        checkReplayContext[env, fresh];
        source
        ,
        LeanFreeEnvironment[lean]
    ]
]
