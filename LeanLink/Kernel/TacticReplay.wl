(* ::Package:: *)

(* This file is loaded in the bridge's private context. A tactic is free to do
   anything permitted by Lean's elaborator. Its mathematical effect is the
   assignment of one or more goals, with typed holes for their successors.
   Neither replay method reads the value of the target theorem. *)

LeanTacticReplay[lean_LeanEnvironment, name_String, opts : OptionsPattern[]] := Replace[
    LeanTacticReplay[lean, {name}, opts],
    batch_Association :> Join[batch["Proofs"][name], <|"Environment" -> batch["Environment"]|>]
]

LeanTacticReplay[term : LeanTerm[data_Association], opts : OptionsPattern[]] := Block[{h = Lookup[data, "_Handle", None], name = Lookup[data, "Name", None]},
    If[! IntegerQ[h] || ! StringQ[name], Return[evaluationFailure["NoHandle", "A tactic proof needs a live Lean declaration."], Block]];
    LeanTacticReplay[LeanEnvironment[<|"_Handle" -> h, name -> term|>], name, opts]
]

LeanTacticsToTypeTheory[lean_LeanEnvironment, name_String, opts : OptionsPattern[LeanTacticReplay]] := Replace[LeanTacticReplay[lean, name, opts], result_Association :> result["Tactics"]]

(* A ProofObject supplies the inference graph as well as the goal. Rebuild
   the whole graph on export. Its source is generated from the input, never
   evaluated from an environment's annotations or recorded tactics. *)
SetAttributes[withEquationProof, HoldRest]

withEquationProof[object_, action_] := catchBridgeFailure @ Block[{symbolic = ProofToLean[object], source, lean, names, $replayEquationLinks, $replayEquationInput = HoldComplete[object]},
    If[FailureQ[symbolic], Throw[symbolic, $bridgeTag]];
    If[! MatchQ[symbolic, _LeanEnvironment], bridgeFailure["EquationalProof", "Expected an equational ProofObject.", {}]];
    source = LeanExportString[symbolic];
    names = Information[symbolic, "DeclOrder"];
    $replayEquationLinks = Information[symbolic, "ProofObjectLinks"];
    lean = LeanImportString[source];
    If[! MatchQ[lean, _LeanEnvironment], bridgeFailure["EquationalLeanCheck", "Lean rejected the equational steps.", {}]];
    WithCleanup[action[lean, names, source, $replayEquationLinks], LeanFreeEnvironment[lean]]
]

LeanTacticReplay[object_ProofObject, opts : OptionsPattern[]] := withEquationProof[
    object
    ,
    Function[{lean, names, source, links},
        Block[{batch, final},
            batch = LeanTacticReplay[lean, names, opts];
            If[FailureQ[batch], Throw[batch, $bridgeTag]];
            final = batch["Proofs"]["FinalGoal"];
            Join[batch, KeyTake[final, {"Proof", "Axioms", "Tactics", "Method"}], <|"Links" -> links, "Source" -> source|>]
        ]
    ]
]

LeanTacticsToTypeTheory[object_ProofObject, opts : OptionsPattern[LeanTacticReplay]] := Replace[LeanTacticReplay[object, opts], result_Association :> result["Tactics"]]

LeanToTypeTheory[object_ProofObject, opts : OptionsPattern[LeanTacticReplay]] := Replace[LeanTacticReplay[object, opts], result_Association :> result["Environment"]]

TypeTheoryToLean[env_TypeTheoryEnvironment, object_ProofObject, OptionsPattern[]] := withEquationProof[
    object
    ,
    Function[{lean, names, source, links},
        With[{checked = exportReplayedTheorems[env, names, lean]},
            If[checked =!= source, bridgeFailure["EquationalReadback", "The equational proof did not round-trip.", {}]];
            checked
        ]
    ]
]

LeanTacticReplay[lean_LeanEnvironment, names : All | {__String}, OptionsPattern[]] := catchBridgeFailure @ Block[{
    h = extractHandle[lean],
    $environmentTerms = First[lean],
    $replayModuleChecks = <||>,
    method = OptionValue[Method],
    $namedTactics = TrueQ[OptionValue["NamedTactics"]],
    base = OptionValue["Environment"],
    evidence = OptionValue["Trace"],
    setup = OptionValue["ModuleSetup"],
    selected,
    terms,
    groups,
    records,
    sources = <||>,
    packages = <||>,
    results = <||>,
    todo,
    ready,
    constants,
    seed,
    prepared,
    peers,
    roots,
    cone,
    origins,
    compared = <||>,
    premises = None,
    shared,
    overlap,
    reference
},
    If[! liveEnvironmentQ[h], bridgeFailure["NoHandle", "Replay needs a live Lean environment.", {}]];
    If[! MatchQ[base, Automatic | TypeTheoryEnvironment[_Symbol]], bridgeFailure["InvalidEnvironment", "Give a TypeTheory environment or Automatic.", {}]];
    If[! MemberQ[{Automatic, "Refine", "StepLemmas"}, method], bridgeFailure["InvalidReplayMethod", "Choose Automatic, \"Refine\" or \"StepLemmas\".", {}]];
    If[ names === All,
        (* Only the modules explicitly loaded by LeanImport. A filtered
           environment still restricts the selection to its visible names. *)
        groups = AssociationMap[All&, DeleteDuplicates[handleInfo[h, "Imports"]]]
        ,
        selected = DeleteDuplicates[names];
        If[! AllTrue[selected, traceTheoremNameQ], bridgeFailure["InvalidTheorem", "Give nonempty Lean theorem names.", {}]];
        terms = AssociationMap[Function[name, checkedLeanTheorem[lean, name]], selected];
        groups = GroupBy[selected, Function[name, terms[name]["Module"]]]
    ];
    KeyValueMap[
        Function[{module, targets},
            With[{capture = captureTheorems[h, module, targets, setup]},
                AssociateTo[sources, module -> capture["Source"]];
                AssociateTo[packages, capture["Proofs"]]
            ]
        ]
        ,
        groups
    ];
    If[ names === All,
        selected = Keys[packages];
        If[selected === {}, bridgeFailure["NoTacticProof", "There are no visible theorem tactic proofs in the selected modules.", {}]];
        terms = AssociationMap[Function[name, checkedLeanTheorem[lean, name]], selected]
    ];
    If[base =!= Automatic && AnyTrue[selected, KeyExistsQ[base, #]&], bridgeFailure["TacticTargetPresent", "The initial environment already contains a requested theorem.", {}]];
    If[base =!= Automatic, checkLeanRules[base]];
    records = KeyTake[packages, selected];
    If[evidence =!= Automatic, compareTrace[evidence, records]];
    withImportState[
        h
        ,
        constants = replayConstants /@ records;
        (* A later theorem in the batch can depend on an earlier one. Check
           those dependencies first, and never preload an answer. *)
        todo = selected;
        seed = base;
        While[todo =!= {},
            ready = Select[todo, Function[name, Intersection[constants[name], todo] === {}]];
            If[ready === {}, bridgeFailure["TacticDependencyCycle", "Circular reference in the requested proofs of `1`.", {todo}]];
            roots = Union[Catenate[Lookup[constants, ready]]];
            cone = If[roots === {}, {}, bridgeCone[roots]];
            (* An auxiliary declaration in Lean can use another target even
               when the assignments do not name that theorem directly. *)
            If[ Intersection[todo, cone] =!= {},
                ready = Select[ready, Function[name, constants[name] === {} || Intersection[bridgeCone[constants[name]], todo] === {}]];
                If[ready === {}, bridgeFailure["TacticDependencyCycle", "A requested proof would preload its target.", {}]];
                roots = Union[Catenate[Lookup[constants, ready]]];
                cone = If[roots === {}, {}, bridgeCone[roots]]
            ];
            (* A caller-supplied environment may use a familiar name for
               a stronger axiom or a different definition. Check the
               overlapping declarations once, including generated members
               of an inductive block. The ordinary empty-seed path needs
               no second import. *)
            If[ base =!= Automatic,
                shared = Select[cone, ! KeyExistsQ[compared, #] && KeyExistsQ[base, constantName[#]]&];
                If[ shared =!= {},
                    overlap = bridgeCone[shared];
                    reference = checkedReplayDependencies[Automatic, overlap, selected];
                    checkReplayContext[base, reference];
                    AssociateTo[compared, AssociationMap[True&, overlap]]
                ]
            ];
            If[ seed === Automatic && ! AssociationQ[$goalAliases],
                seed = replayPremises[h, cone, todo];
                premises = {cone, seed}
                ,
                seed = checkedReplayDependencies[seed, cone, todo]
            ];
            (* Admit each group of independent theorems only after all of
               their steps have been checked. StepLemmas can extend the
               shared seed with definitions, never with a sibling theorem. *)
            peers = <||>;
            Do[
                prepared = prepareReplay[seed, records[name], terms[name], method, sources[terms[name]["Module"]]];
                seed = prepared["Proof"]["Environment"];
                AssociateTo[peers, name -> prepared];
                AssociateTo[results, name -> prepared]
                ,
                {name, ready}
            ];
            If[peers =!= <||>, seed = declareReplays[seed, peers]];
            todo = Select[todo, ! KeyExistsQ[results, #]&]
        ];
        If[ListQ[premises], rememberPremises[h, premises]];
        origins = Replace[handleInfo[h, "ReplayOrigins"], None -> <||>];
        $handleSource[h, "ReplayOrigins"] = Join[origins, #["Annotation"]["LeanLink"]["SourceHash"]& /@ results];
        <|"Environment" -> seed, "Proofs" -> KeyTake[results, selected]|>
    ]
]

(* Lean's kernel checks the module. The axiom audit is transitive, including
   admissions hidden behind a named lemma or a tactic-generated declaration. *)
checkedLeanTheorem[lean_, name_] := Block[{term = lean[name], module, axioms, check},
    If[! MatchQ[term, _LeanTerm] || term["Kind"] =!= "theorem", bridgeFailure["LeanTheoremExpected", "`1` is not a theorem in the given Lean environment.", {name}]];
    module = term["Module"];
    If[! StringQ[module], bridgeFailure["LeanSourceMissing", "Cannot locate the declaring module for `1`.", {name}]];
    axioms = term["Axioms"];
    If[! MatchQ[axioms, {___String}] || MemberQ[axioms, "sorryAx"], bridgeFailure["LeanAdmission", "Could not verify an admission-free proof of `1`.", {name}]];
    If[! KeyExistsQ[$replayModuleChecks, module], AssociateTo[$replayModuleChecks, module -> term["KernelCheck"]]];
    check = $replayModuleChecks[module];
    If[! MatchQ[check, Success["KernelChecked", _]], bridgeFailure["LeanKernelCheck", "Lean rejected the module declaring `1`.", {name}]];
    <|"Module" -> module, "Axioms" -> axioms, "KernelCheck" -> check|>
]

replaySource[h_, module_] := Block[{texts = handleInfo[h, "Texts"], file},
    If[AssociationQ[texts] && KeyExistsQ[texts, module], Return[texts[module], Block]];
    file = moduleSourceFile[h, module];
    If[! StringQ[file] || FileType[file] =!= File, bridgeFailure["LeanSourceMissing", "The source of module `1` is required for tactic replay.", {module}]];
    FromCharacterCode[Normal[ReadByteArray[file]], "UTF-8"]
]

readProofStream[path_String] := Block[{objects, first, last, rows},
    objects = Quiet[ImportByteArray[ByteArray[ToCharacterCode[#, "UTF-8"]], "RawJSON"]& /@ Import[path, "Lines", CharacterEncoding -> "UTF-8"]];
    If[! MatchQ[objects, {_Association, ___Association, _Association}], bridgeFailure["InvalidTacticTrace", "Expected a complete theorem trace.", {}]];
    first = First[objects];
    last = Last[objects];
    rows = objects[[2 ;; -2]];
    If[ first["schema"] =!= "leanlink-tactic-trace"
    || first["version"] =!= 2
    || last["record"] =!= "end"
    || last["proofs"] =!= Length[rows]
    || ! AllTrue[rows, #["record"] === "proof" && StringQ[#["name"]]&]
    || ! DuplicateFreeQ[#["name"]& /@ rows],
        bridgeFailure["InvalidTacticTrace", "The proof trace has an invalid header, record count or theorem name.", {}]
    ];
    AssociationThread[#["name"]& /@ rows, rows]
]

captureTheorems[h_, module_, targets_, setup_] := Block[{source = replaySource[h, module], project = handleInfo[h, "ProjectDir"], dir = CreateDirectory[], input, output, trace, records, selected, result},
    WithCleanup[
        input = FileNameJoin[{dir, "Source.lean"}];
        output = FileNameJoin[{dir, "theorems.ndjson"}];
        With[{stream = OpenWrite[input, BinaryFormat -> True]},
            WithCleanup[BinaryWrite[stream, ToCharacterCode[source, "UTF-8"], "Byte"], Close[stream]]
        ];
        trace = Block[{$traceSearchPath = handleInfo[h, "SearchPath"]},
            LeanTacticTrace[File[input], module, File[output], "Theorems" -> targets, "ModuleSetup" -> setup, "ProjectDir" -> If[StringQ[project], project, dir]]
        ];
        If[FailureQ[trace], Throw[trace, $bridgeTag]];
        If[trace =!= File[output], bridgeFailure["LeanTacticTraceFailed", "Could not capture tactic assignments in `1`.", {module}]];
        records = readProofStream[output];
        selected = If[targets === All, Select[Keys[records], KeyExistsQ[$environmentTerms, #]&], targets];
        Do[
            If[! KeyExistsQ[records, name], bridgeFailure["NoTacticProof", "There is no authored tactic proof for `1` in `2`.", {name, module}]];
            result = records[name];
            If[KeyExistsQ[result, "error"], bridgeFailure["TacticAssignment", "Cannot reconstruct the steps of `1`. `2`", {name, result["error"]}]];
            validateGoalGraph[result, source]
            ,
            {name, selected}
        ];
        <|"Source" -> source, "Proofs" -> KeyTake[records, selected]|>
        ,
        DeleteDirectory[dir, DeleteContents -> True]
    ]
]

(* Supplied records are assertions to compare with a fresh elaboration. Only
   WXF emitted locally by the pinned shim ever reaches BinaryDeserialize. *)
compareTrace[provided_, records_] := Block[{expected},
    expected = Replace[provided, {File[path_String] /; FileType[path] === File :> readProofStream[path], row_Association /; Lookup[row, "record", None] === "proof" :> <|row["name"] -> row|>}];
    If[! AssociationQ[expected], bridgeFailure["InvalidTacticTrace", "Give a proof record, an association keyed by name, or a theorem trace file.", {}]];
    KeyValueMap[Function[{name, row}, If[Lookup[expected, name, None] =!= row, bridgeFailure["TacticTraceMismatch", "The supplied trace of `1` differs from a fresh elaboration.", {name}]]], records]
]

(* Ranges in Lean's file map address UTF-8 bytes and exclude the upper end.
   A source slice is never indexed by the WL character position. *)
proofSlice[bytes_, {start_Integer, stop_Integer}] /; 0 <= start <= stop <= Length[bytes] := If[start === stop, "", FromCharacterCode[Take[bytes, {start + 1, stop}], "UTF-8"]]

proofSlice[_, _] := bridgeFailure["TacticSourceRange", "An authored range is outside its source file.", {}]

validateGoalGraph[row_, source_] := Block[{steps = row["steps"], events = row["events"], bytes = ToCharacterCode[source, "UTF-8"], ids, byID, byEvent, seen = <||>, event, links, locals, prefix, child, id},
    If[! MatchQ[steps, {__Association}] || ! MatchQ[events, {__Association}], bridgeFailure["TacticTraceEmpty", "No assignments were captured for `1`.", {row["name"]}]];
    ids = Lookup[steps, "id"];
    byID = AssociationThread[ids, steps];
    byEvent = AssociationThread[Lookup[events, "event"], events];
    If[! DuplicateFreeQ[ids] || Length[byEvent] =!= Length[events] || row["root"] =!= First[ids], bridgeFailure["TacticGoalID", "A goal or event of `1` is duplicated or missing.", {row["name"]}]];
    Scan[
        Function[
            e,
            If[TrueQ[e["original"]] && e["source"] =!= proofSlice[bytes, e["span"]], bridgeFailure["TacticSourceRange", "The source of event `1` does not match its byte span.", {e["event"]}]]
        ],
        events
    ];
    AssociateTo[seen, First[ids] -> True];
    Do[
        id = step["id"];
        event = Lookup[byEvent, step["event"], None];
        links = step["children"];
        If[ ! AssociationQ[event]
        || ! MemberQ[event["before"], id]
        || ! KeyExistsQ[seen, id]
        || ! DuplicateFreeQ[links]
        || ! AllTrue[links, KeyExistsQ[byID, #]&]
        || MemberQ[links, id]
        || Sort[step["assignment"]["holes"]] =!= Sort[links]
        || Sort[step["parameters"]] =!= Sort[links]
        || Length[step["obligations"]] =!= Length[links]
        || Length[step["inherited"]] =!= Length[links]
        || ! Between[step["dependencies"], {0, Length[links]}],
            bridgeFailure["TacticBranchLink", "A branch of goal `1` is missing, duplicated or attached to the wrong assignment.", {id}]
        ];
        locals = step["locals"];
        Do[
            child = byID[links[[i]]];
            prefix = step["inherited"][[i]];
            If[
                ! MemberQ[{0, Length[locals]}, prefix] || prefix > Length[child["locals"]] || Take[child["locals"], prefix] =!= Take[locals, prefix] || Complement[step["obligations"][[i]]["holes"], links] =!= {},
                bridgeFailure["TacticBranchContext", "The inherited hypotheses or dependencies of `1` do not match its parent.", {links[[i]]}]
            ];
            AssociateTo[seen, links[[i]] -> True]
            ,
            {i, Length[links]}
        ]
        ,
        {step, steps}
    ];
    True
]

replayConstants[trace_] := Union[
    Catenate[Lookup[Join[{trace["type"]}, Catenate[Function[s, Join[Lookup[s, {"assignment", "target", "lifted", "liftedType"}], s["obligations"]]] /@ trace["steps"]]], "constants"]]
]

replayDependencies[base_, roots_, absent_] := checkedReplayDependencies[base, If[roots === {}, {}, bridgeCone[roots]], absent]

(* Only the first, target-free import is reusable, never a proof, a step
   definition or a caller's seed. Keep at most one checked environment.
   LeanFreeEnvironment drops the handle data. A new source import always
   checks its own dependencies, even when it uses the same module name. *)
$replaySeedOwner = None

rememberPremises[h_, premises_] := (
    If[liveEnvironmentQ[$replaySeedOwner] && $replaySeedOwner =!= h, $handleSource[$replaySeedOwner] = KeyDrop[$handleSource[$replaySeedOwner], "ReplayPremises"]];
    $replaySeedOwner = h;
    $handleSource[h, "ReplayPremises"] = premises
)

replayPremises[h_, cone_, absent_] := Block[{prior = handleInfo[h, "ReplayPremises"]},
    If[ $recheckingHandle === h && MatchQ[prior, {_List, TypeTheoryEnvironment[_Symbol]}] && First[prior] === cone && Intersection[absent, cone] === {} && AllTrue[
        absent,
        ! KeyExistsQ[Last[prior], #]&
    ],
        Last[prior],
        checkedReplayDependencies[Automatic, cone, absent]
    ]
]

checkedReplayDependencies[base_, cone_, absent_] := Block[{seed, order, declarations, environment},
    If[Intersection[absent, cone] =!= {}, bridgeFailure["TacticTargetPresent", "The proof would import the target `1` as a dependency.", {Intersection[absent, cone]}]];
    If[MemberQ[cone, "sorryAx"], bridgeFailure["LeanAdmission", "An assignment depends on sorryAx.", {}]];
    seed = Replace[base, Automatic :> TypeTheoryEnvironment[]];
    order = Select[cone, ! KeyExistsQ[seed, constantName[#]]&];
    If[order === {}, Return[seed, Block]];
    Block[{$fieldTerms = <||>, $fieldSeed = None},
        If[coreTermsQ[] && fieldsTableQ[], $fieldTerms = fieldTable[Catenate[fieldNames /@ order]]];
        declarations = Catenate[Function[name, importedDeclarations[seed, name]] /@ order];
        environment = withKernelSeed[$fieldSeed, TypeTheoryEnvironment[seed, declarations, Sequence @@ batchOptions[]]];
        If[FailureQ[environment], locateFailure[seed, order, environment]];
        If[! MatchQ[environment, TypeTheoryEnvironment[_Symbol]], bridgeFailure["TacticDependencies", "TypeTheory did not return a checked dependency environment.", {}]];
        Scan[Function[name, checkRecursor[environment, name]], Select[order, constantKind[#] === "inductive"&]];
        environment
    ]
]

(* An expression contains a DAG. Reuse its nodes and translate the holes of
   this particular assignment by id. Hole numbers are local to the step. *)
replayCore[item_, holes_ : <||>] := Block[{bytes, graph, $replayHoles = holes, $coreTerms = <||>},
    bytes = BaseDecode[item["wxfHex"], "Base16"];
    graph = Quiet[BinaryDeserialize[bytes]];
    If[! MatchQ[graph, LeanShared[{__}]], bridgeFailure["TacticExpression", "The shim did not return a shared Lean expression.", {}]];
    sharedCore[First[graph]]
]

replayEqualQ[env_, first_, second_] := SameQ[first, second] || TrueQ[
    WolframInstitute`TypeTheory`PackageScope`catchKernelFailure[WolframInstitute`TypeTheory`PackageScope`withKernelCaches[WolframInstitute`TypeTheory`PackageScope`definitionallyEqualQ[env, <||>, first, second]]]
]

initialReplay[env_, statement_, levels_] := WolframInstitute`TypeTheory`PackageScope`newProofState[env, statement, HoldComplete /@ levels]

(* A native decision procedure names its inputs through generated
   definitions and assumes only the Boolean result. Lean's assignment
   inlines those definitions, while the assumption still refers to them.
   An inlined certificate string is thousands of applications deep. Use
   the definitions the assumption already depends on. TypeTheory checks
   the resulting term like any other. *)
$decisionAssumption = "._native." ~~ ("native_decide" | "decide" | "bv_decide") ~~ ".ax_"

decisionDefinitions[environment_, axiom_String] := With[{prefix = First[StringSplit[axiom, "._native.", 2]] <> ".", record = WolframInstitute`TypeTheory`PackageScope`constantRecord[environment, HoldComplete[axiom]]},
    If[ ! AssociationQ[record] || ! KeyExistsQ[record, "Type"],
        {},
        DeleteDuplicates[Cases[record["Type"], WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[name_String], {}] /; StringStartsQ[name, prefix] :> name, {0, Infinity}]]
    ]
]

decisionValues[environment_, term_] := Block[{axioms, names},
    axioms = DeleteDuplicates[Cases[term, WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[name_String], _] /; StringContainsQ[name, $decisionAssumption] :> name, {0, Infinity}]];
    names = Union @@ (decisionDefinitions[environment, #]& /@ axioms);
    Association[
        Function[name,
            With[{record = WolframInstitute`TypeTheory`PackageScope`constantRecord[environment, HoldComplete[name]]},
                If[AssociationQ[record] && KeyExistsQ[record, "Value"] && FreeQ[record["Value"], _Missing] && Lookup[record, "UniverseParameters", {}] === {}, name -> record["Value"], Nothing]
            ]
        ] /@ names
    ]
]

shareDecisionDefinitions[proof_, TypeTheoryTactic["Refine", term_, rest___]] := With[{values = ReverseSortBy[decisionValues[proof["Environment"], term], LeafCount]},
    If[ Length[values] === 0,
        TypeTheoryTactic["Refine", term, rest]
        ,
        (* The tactic holds its arguments. *)
        With[{shared = term /. KeyValueMap[Function[{name, value}, Verbatim[value] -> WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[name], {}]], values]},
            TypeTheoryTactic["Refine", shared, rest]
        ]
    ]
]

shareDecisionDefinitions[_, tactic_] := tactic

replayAction[proof_, tactic_, id_] := With[{after = shareDecisionDefinitions[proof, tactic][proof]},
    If[! MatchQ[after, TypeTheoryProof[_Association]], Throw[Failure["TacticStepRejected", <|"Goal" -> id, "Reason" -> If[FailureQ[after], First[after], "InvalidProofState"]|>], $bridgeTag]];
    after
]

prepareReplay[env_, trace_, term_, requested_, source_, goal_ : Automatic] := Block[{name = trace["name"], $currentConstant = trace["name"], statement, levels = trace["universes"], result, proof, method, bytes, original, seed, steps, initial, annotation},
    If[KeyExistsQ[env, name], bridgeFailure["TacticTargetPresent", "The theorem `1` must be absent before replay.", {name}]];
    statement = fieldTerm[name, "Type"];
    If[ ! replayEqualQ[env, statement, replayCore[trace["type"]]] || levels =!= universeParameters[name],
        bridgeFailure["TacticStatement", "The elaborated statement of `1` differs from the original Lean declaration.", {name}]
    ];
    If[ goal =!= Automatic,
        If[! replayEqualQ[env, statement, goal["Statement"]], bridgeFailure["TacticStatement", "Lean proved a different proposition from the supplied TypeTheory goal.", {}]];
        statement = goal["Statement"];
        levels = First /@ goal["UniverseParameters"]
    ];
    initial = initialReplay[env, statement, levels];
    method = Replace[requested, Automatic :> If[MemberQ[initial["Properties"], "CoreGoals"], "Refine", "StepLemmas"]];
    (* a named tactic is compared with the goals of the refinement: the goals of step lemmas close over their contexts *)
    If[$namedTactics && method =!= "Refine", bridgeFailure["NamedTacticsNeedRefine", "Named tactics need Method -> \"Refine\", which needs a TypeTheory with core goals.", {}]];
    bytes = ToCharacterCode[source, "UTF-8"];
    original = proofSlice[bytes, trace["commandSpan"]];
    result = Switch[ method,
        "Refine",
            replayRefinements[initial, trace, original]
        ,
        "StepLemmas",
            replayLemmas[env, statement, trace, levels]
    ];
    proof = result["Proof"];
    steps = result["Steps"];
    If[! MatchQ[proof, TypeTheoryProof[_Association]] || tacticProofData[proof]["Goals"] =!= {}, bridgeFailure["TacticOpenGoals", "The proof of `1` is incomplete.", {name}]];
    seed = proof["Environment"];
    If[KeyExistsQ[seed, name], bridgeFailure["TacticTargetPresent", "The replay seed already contains `1`.", {name}]];
    annotation = <|
        "LeanLink" -> <|
            "Version" -> 1,
            "Method" -> method,
            "Name" -> name,
            "Source" -> original,
            "Span" -> trace["commandSpan"],
            "SourceHash" -> Hash[source, "SHA256", "HexString"],
            "TraceHash" -> Hash[trace, "SHA256", "HexString"],
            "Steps" -> steps,
            "Axioms" -> term["Axioms"]
        |>
    |>;
    If[ AssociationQ[$replayEquationLinks] && KeyExistsQ[$replayEquationLinks, name],
        annotation["LeanLink", "ProofObject"] = $replayEquationLinks[name];
        (* Save one inert copy of the input graph. Reading a .tte never
           evaluates the object or any code in its metadata. *)
        If[name === "FinalGoal", annotation["LeanLink", "InputProof"] = $replayEquationInput]
    ];
    Join[term, <|"Name" -> name, "Method" -> method, "Proof" -> proof, "Tactics" -> proof["Tactics"], "Steps" -> steps, "Trace" -> trace, "Source" -> original, "Annotation" -> annotation|>]
]

(* Reading a displayed declaration delaborates the whole proof. On large
   case trees that can expand shared terms just to read back the tactics. *)
recordedActionsQ[env_, name_, actions_] := KeyExistsQ[env, name] && Lookup[WolframInstitute`TypeTheory`PackageScope`constantRecord[env, HoldComplete[name]], "Tactics", None] === HoldComplete[actions]

declareReplays[seed_, proofs_] := Block[{declarations, checked},
    declarations = KeyValueMap[
        Function[{name, p},
            Construct[
                TypeTheoryTheorem,
                name,
                tacticProofData[p["Proof"]]["Statement"],
                p["Proof"],
                "UniverseParameters" -> (First /@ tacticProofData[p["Proof"]]["UniverseParameters"]),
                "Annotation" -> p["Annotation"]
            ]
        ]
        ,
        proofs
    ];
    checked = TypeTheoryEnvironment[seed, declarations, Sequence @@ batchOptions[]];
    If[ ! MatchQ[checked, TypeTheoryEnvironment[_Symbol]],
        Throw[Failure["TacticDeclaration", <|"Names" -> Keys[proofs], "Reason" -> If[FailureQ[checked], First[checked], "InvalidEnvironment"]|>], $bridgeTag]
    ];
    Do[If[! recordedActionsQ[checked, name, proofs[name]["Tactics"]], bridgeFailure["TacticDeclaration", "The checked tactics of `1` did not match the replay.", {name}]], {name, Keys[proofs]}];
    checked
]

(* On releases without Refine, quantify over each new goal's local
   telescope. Each resulting closed rule is a checked definition. Apply
   introduces its independent premises, and Exact closes a leaf. A witness
   occurring in another premise's type is explicitly supplied by its rule. *)
stepLemmaName[key_, id_] := "LeanLink.step_" <> key <> "_" <> StringReplace[id, Except[LetterCharacter | DigitCharacter] -> "_"]

stepLemmaHead[name_, {}] := name

stepLemmaHead[name_, levels_] := surfaceSubscript @@ Prepend[levels, name]

stepLemmaTactic[cmd_, HoldComplete[arg_]] := TypeTheoryTactic[cmd, arg]

(* A generated simplifier or closing rfl can lack a source range. Keep
   the raw event id and identify its nearest authored ancestor separately.
   Lean's anonymous syntax for a rewrite rule is a child of rewriteSeq. *)
stepRecord[step_, events_, index_] := Block[{event = events[step["event"]], origin, kind, parent, row},
    origin = event;
    While[! TrueQ[origin["original"]] && KeyExistsQ[events, origin["parent"]],
        parent = events[origin["parent"]];
        If[parent["event"] >= origin["event"], bridgeFailure["TacticEventCycle", "Circular tactic provenance.", {}]];
        origin = parent
    ];
    kind = event["kind"];
    If[kind === "null" && KeyExistsQ[events, event["parent"]] && events[event["parent"]]["kind"] === "Lean.Parser.Tactic.rewriteSeq", kind = "Lean.Parser.Tactic.rwRule"];
    row = <|
        "Id" -> step["id"],
        "Case" -> Replace[step["case"], Null -> None],
        "Event" -> event["event"],
        "Kind" -> kind,
        "SourceEvent" -> If[TrueQ[origin["original"]], origin["event"], None],
        "Source" -> origin["source"],
        "Span" -> origin["span"],
        "Children" -> step["children"],
        "TacticIndex" -> index
    |>;
    If[KeyExistsQ[step, "expansion"], row["Expansion"] = step["expansion"]];
    If[KeyExistsQ[step, "mutual"], row["Mutual"] = step["mutual"]];
    If[KeyExistsQ[step, "recursiveCalls"], row["RecursiveCalls"] = step["recursiveCalls"]];
    row
]

(* Evaluate sharing once, in dependency order. A value selected by a
   nested tactic can itself require several subsidiary assignments. *)
foldParameters[table_, roots_, combine_] := Block[{pending = roots, done = <||>, active = <||>, k, args},
    While[pending =!= {},
        k = First[pending];
        args = table[k]["parameters"];
        Which[
            KeyExistsQ[done, k],
                pending = Rest[pending]
            ,
            AllTrue[args, KeyExistsQ[done, #]&],
                AssociateTo[done, k -> combine[k, Lookup[done, args]]];
                pending = Rest[pending]
            ,
            KeyExistsQ[active, k],
                bridgeFailure["TacticDependencyCycle", "Circular goal dependency at `1`.", {k}]
            ,
            True,
                AssociateTo[active, k -> True];
                pending = Join[args, pending]
        ]
    ];
    done
]

lemmaArgument[heads_, table_, id_] := foldParameters[table, {id}, Function[{k, arguments}, surfaceConstruct @@ Prepend[arguments, heads[k]]]][id]

replayParameterOrder[table_, ids_] := Keys[foldParameters[table, ids, Function[{k, args}, k]]]

(* A by-block can compute data used by a later, dependently typed
   application. For example, Fin.ext h is well typed for the particular
   index supplied by «by exact i», not an arbitrary value of Fin n.
   Check the inner value independently and use its definition in the
   enclosing assignment. Propositional premises stay ordinary subgoals. *)
inlineValues[env_, steps_] := Block[{candidates, byID, entry, type, sort},
    candidates = DeleteDuplicates[Catenate[Lookup[steps, "inlined"]]];
    If[candidates === {}, Return[{}, Block]];
    byID = AssociationThread[Lookup[steps, "id"], steps];
    Select[
        candidates
        ,
        Function[id,
            entry = byID[id];
            type = replayCore[entry["target"]];
            sort = WolframInstitute`TypeTheory`PackageScope`catchKernelFailure[WolframInstitute`TypeTheory`PackageScope`withKernelCaches[WolframInstitute`TypeTheory`PackageScope`sortLevel[env, <||>, type]]];
            ! FailureQ[sort] && sort =!= 0
        ]
    ]
]

specializeRule[body_, {}, _] := body

specializeRule[body_, {id_, rest___}, values_] := If[ KeyExistsQ[values, id],
    specializeRule[WolframInstitute`TypeTheory`PackageScope`instantiateBoundVariable[body[[3]], values[id]], {rest}, values],
    ReplacePart[body, 3 -> specializeRule[body[[3]], {rest}, values]]
]

specializeStep[entry_, values_] := Block[{args = entry["parameters"], remaining, prefix},
    If[DisjointQ[args, Keys[values]], Return[entry, Block]];
    remaining = Select[args, ! KeyExistsQ[values, #]&];
    prefix = Intersection[Take[args, entry["dependencies"]], remaining];
    Join[entry, <|"parameters" -> remaining, "dependencies" -> Length[prefix]|>]
]

ruleDeclaration[entry_, names_, levels_, values_] := Block[{args = entry["parameters"], value = replayCore[entry["lifted"]], type = replayCore[entry["liftedType"]]},
    If[ ! DisjointQ[args, Keys[values]],
        value = specializeRule[value, args, values];
        type = specializeRule[type, args, values]
    ];
    Construct[TypeTheoryDefinition, names[entry["id"]], Typed[value, type], "UniverseParameters" -> levels]
]

(* One tactic can close a goal and, by unification, a sibling goal that
   an earlier step left open. Lean types the closed goal with the value
   of that sibling, so its assignment refers to the same checked value. *)
simultaneousValues[steps_] := Block[{byID = AssociationThread[Lookup[steps, "id"], steps]},
    DeleteDuplicates[Catenate[
        Function[step,
            Select[step["parameters"], Function[id, byID[id]["event"] === step["event"] && byID[id]["parameters"] === {} && AnyTrue[steps, #["id"] =!= step["id"] && MemberQ[#["children"], id]&]]]
        ] /@ steps
    ]]
]

replayLemmas[env_, statement_, trace_, levels_] := Block[{
    steps = trace["steps"],
    events = trace["events"],
    ids,
    byID,
    byEvent,
    names,
    heads,
    inputs,
    values,
    declarations,
    targets,
    pending,
    seed,
    proof,
    data,
    id,
    step,
    args,
    rest,
    fixed,
    fixedArgs,
    action,
    helper,
    indices = <||>,
    key,
    result,
    goal
},
    ids = Lookup[steps, "id"];
    byID = AssociationThread[ids, steps];
    byEvent = AssociationThread[Lookup[events, "event"], events];
    key = StringTake[Hash[trace, "SHA256", "HexString"], 32];
    names = AssociationMap[stepLemmaName[key, #]&, ids];
    If[! DuplicateFreeQ[Values[names]] || AnyTrue[Values[names], KeyExistsQ[env, #]&], bridgeFailure["TacticLemmaConflict", "A step name for `1` is already in use.", {trace["name"]}]];
    heads = stepLemmaHead[#, levels]& /@ names;
    targets = replayCore[#["target"]]& /@ byID;
    inputs = replayParameterOrder[byID, Join[inlineValues[env, steps], simultaneousValues[steps]]];
    values = AssociationMap[
        Construct[
            coreHead["constantReference"]
            ,
            With[{name = names[#]},
                HoldComplete[name]
            ]
            ,
            coreHead["levelParameter"] /@ (HoldComplete /@ levels)
        ]&
        ,
        inputs
    ];
    declarations = ruleDeclaration[#, names, levels, values]& /@ Join[Lookup[byID, inputs], Select[steps, ! KeyExistsQ[values, #["id"]]&]];
    If[inputs =!= {}, byID = specializeStep[#, values]& /@ byID];
    seed = TypeTheoryEnvironment[env, declarations, Sequence @@ batchOptions[]];
    If[ ! MatchQ[seed, TypeTheoryEnvironment[_Symbol]] || ! AllTrue[Values[names], KeyExistsQ[seed, #]&],
        Throw[Failure["TacticRuleRejected", <|"Name" -> trace["name"], "Reason" -> If[FailureQ[seed], First[seed], "MissingRule"]|>], $bridgeTag]
    ];
    pending = {trace["root"]};
    proof = initialReplay[seed, statement, levels];
    While[pending =!= {},
        id = First[pending];
        step = byID[id];
        data = tacticProofData[proof];
        If[Length[data["Goals"]] =!= Length[pending], bridgeFailure["TacticGoalCount", "Unexpected number of goals before `1`.", {id}]];
        goal = data["Metavariables"][First[data["Goals"]]];
        If[goal["Context"] =!= <||> || ! replayEqualQ[seed, goal["Type"], targets[id]], bridgeFailure["TacticGoalMismatch", "The goal before `1` differs from Lean's goal.", {id}]];
        args = step["parameters"];
        fixed = If[KeyExistsQ[indices, id], args, Take[args, step["dependencies"]]];
        rest = Drop[args, Length[fixed]];
        fixedArgs = Function[k, lemmaArgument[heads, byID, k]] /@ fixed;
        helper = surfaceConstruct @@ Prepend[fixedArgs, heads[id]];
        action = stepLemmaTactic[If[rest === {}, "Exact", "Apply"], heldSurface[helper]];
        proof = replayAction[proof, action, id];
        If[! KeyExistsQ[indices, id], AssociateTo[indices, id -> Length[proof["Tactics"]]]];
        Scan[Function[k, If[! KeyExistsQ[indices, k], AssociateTo[indices, k -> indices[id]]]], FixedPoint[Function[seen, Union[seen, Catenate[byID[#]["parameters"]& /@ seen]]], fixed]];
        pending = Join[rest, Rest[pending]]
    ];
    Do[If[! KeyExistsQ[indices, input], AssociateTo[indices, input -> indices[SelectFirst[steps, MemberQ[#["children"], input]&]["id"]]]], {input, Reverse[inputs]}];
    result = Function[s, Join[stepRecord[s, byEvent, Lookup[indices, s["id"], None]], <|"Lemma" -> names[s["id"]]|>]] /@ steps;
    <|"Proof" -> proof, "Steps" -> result|>
]

(* A value computed by an inner by-block may itself use a checked
   value. Give each input just the prefix of earlier lets it needs.
   Positions in this prefix agree with positions in the outer goal. *)
inlinePlan[_, {}] := <||>

inlinePlan[table_, inputs_] := Block[{sizes = <||>},
    foldParameters[
        table
        ,
        inputs
        ,
        Function[{key, earlier},
            With[{required = Max[0, earlier]},
                If[ MemberQ[inputs, key],
                    AssociateTo[sizes, key -> required];
                    Length[sizes]
                    ,
                    required
                ]
            ]
        ]
    ];
    sizes
]

inlineGoals[entry_, items_, sizes_, ids_] := Append[
    MapThread[Function[{item, n}, inlineGoal[unpackTelescope[item, replayCore[item["target"]], 0], Take[items, n], Take[ids, n]]], {items, sizes}],
    inlineGoal[entry, items, ids]
]

replayRefinements[initial_, trace_, source_] /; ! MemberQ[initial["Properties"], "CoreGoals"] := bridgeFailure[
    "RefineUnavailable",
    "The active TypeTheory version does not support Refine. Use Method -> \"StepLemmas\".",
    {}
]

(* A saved annotation is data, never executable input. To re-export
   authored tactic syntax, obtain the source from a live Lean environment
   and reconstruct all scripts, rules and statements from scratch. *)
replayRecord[environment_, name_] := WolframInstitute`TypeTheory`PackageScope`catchKernelFailure[WolframInstitute`TypeTheory`PackageScope`constantRecord[environment, HoldComplete[name]]]

replayedTheoremQ[env_, name_String] := KeyExistsQ[env, name] && MatchQ[replayRecord[env, name], KeyValuePattern[{"Kind" -> "Theorem", "Annotation" -> KeyValuePattern["LeanLink" -> _Association]}]]

replayedTheoremQ[_, _] := False

(* A proof of a dependency can itself have been replayed earlier, so the
   proof expression may differ. The proposition and its assumptions must
   still agree. Compare the computation rules of every other declaration
   directly. Descriptive annotations do not enter definitional equality. *)
sameReplayDependencyQ[actual_, expected_, name_HoldComplete] := Block[{left, right, term, axioms},
    left = WolframInstitute`TypeTheory`PackageScope`constantRecord[actual, name];
    right = WolframInstitute`TypeTheory`PackageScope`constantRecord[expected, name];
    left = KeyDrop[left, {"Tactics", "Annotation", "Height"}];
    right = KeyDrop[right, {"Tactics", "Annotation", "Height"}];
    If[left === right, Return[True, Block]];
    If[left["Kind"] =!= "Theorem" || KeyDrop[left, "Value"] =!= KeyDrop[right, "Value"], Return[False, Block]];
    term = Construct[TypeTheoryTerm, First[name], actual];
    axioms = TypeTheoryAxiomClosure[term];
    AssociationQ[axioms] && Information[term, "Holes"] === <||> && KeySort[axioms] === KeySort[TypeTheoryAxiomClosure[Construct[TypeTheoryTerm, First[name], expected]]]
]

checkReplayContext[actual_, expected_] := Block[{mismatch},
    mismatch = SelectFirst[
        WolframInstitute`TypeTheory`PackageScope`environmentNames[expected],
        Function[name, ! WolframInstitute`TypeTheory`PackageScope`constantDeclaredQ[actual, name] || ! TrueQ[sameReplayDependencyQ[actual, expected, name]]],
        None
    ];
    If[mismatch =!= None, bridgeFailure["TacticDependencyMismatch", "The declaration or assumptions of `1` differ from the checked Lean dependencies.", {HoldForm @@ mismatch}]]
]

originalLeanEnvironment[env_LeanEnvironment, _, _] := env

originalLeanEnvironment[None, names_, origins_] := Block[{h, stored},
    h = SelectFirst[
        Keys[$handleSource]
        ,
        Function[k,
            stored = handleInfo[k, "ReplayOrigins"];
            AssociationQ[stored] && AllTrue[names, Lookup[stored, #, None] === origins[#]["SourceHash"]&]
        ]
        ,
        None
    ];
    If[! IntegerQ[h], bridgeFailure["TacticOriginRequired", "Supply the original Lean environment with \"LeanEnvironment\" to recheck this saved script.", {}]];
    withImportState[h, LeanEnvironment[Append[AssociationMap[Function[name, LeanTerm[<|"Name" -> name, "Kind" -> constantKind[name], "_Handle" -> h|>]], names], "_Handle" -> h]]]
]

(* Comparing the actual declarations prevents an unchanged theorem and
   altered tactics (or an altered helper definition) from passing together. *)
sameReplayRecordQ[env_, fresh_, name_] := Block[{a, b, fields = {"Kind", "UniverseParameters", "Type", "Value", "Tactics", "Annotation"}},
    If[! KeyExistsQ[env, name] || ! KeyExistsQ[fresh, name], Return[False, Block]];
    a = replayRecord[env, name];
    b = replayRecord[fresh, name];
    AssociationQ[a] && AssociationQ[b] && KeyTake[a, fields] === KeyTake[b, fields]
]

exportReplayedTheorems[env_, selected_, original_] := Block[{names = DeleteDuplicates[selected], origins, lean, h, modules, source, methods, replay, records, rules, last, result, fresh, project, compiled, $replayModuleChecks = <||>, term, tail, parts},
    If[! AllTrue[names, replayedTheoremQ[env, #]&], bridgeFailure["MixedTacticOrigins", "Export one group of source-backed theorems at a time.", {}]];
    origins = AssociationMap[Function[name, replayRecord[env, name]["Annotation"]["LeanLink"]], names];
    If[ AnyTrue[Values[origins], KeyExistsQ[#, "Goal"]&],
        If[Length[names] =!= 1, bridgeFailure["MixedTacticOrigins", "Export one proof of a TypeTheory goal at a time.", {}]];
        Return[exportGoalProof[env, First[names], First[Values[origins]], original], Block]
    ];
    methods = DeleteDuplicates[Lookup[Values[origins], "Method"]];
    If[! MatchQ[methods, {"Refine" | "StepLemmas"}], bridgeFailure["MixedTacticOrigins", "Export proofs checked by the same replay method together.", {}]];
    lean = originalLeanEnvironment[original, names, origins];
    h = extractHandle[lean];
    If[! liveEnvironmentQ[h], bridgeFailure["TacticOriginRequired", "The source environment is no longer available.", {}]];
    modules = DeleteDuplicates[Function[name, lean[name]["Module"]] /@ names];
    If[! MatchQ[modules, {_String}], bridgeFailure["MixedTacticOrigins", "Select theorems from a single Lean source module.", {}]];
    source = replaySource[h, First[modules]];
    With[{digest = Hash[source, "SHA256", "HexString"]},
        If[! AllTrue[names, origins[#]["SourceHash"] === digest&], bridgeFailure["TacticSourceChanged", "The source differs from the module used for replay.", {}]]
    ];
    replay = Block[{$recheckingHandle = h},
        LeanTacticReplay[lean, names, Method -> First[methods]]
    ];
    If[FailureQ[replay], Throw[replay, $bridgeTag]];
    records = replay["Proofs"];
    fresh = replay["Environment"];
    checkLeanRules[env];
    Do[
        rules = Cases[records[name]["Steps"], row_Association /; KeyExistsQ[row, "Lemma"] :> row["Lemma"]];
        If[ ! sameReplayRecordQ[env, fresh, name] || ! AllTrue[rules, sameReplayRecordQ[env, fresh, #]&],
            bridgeFailure["TacticReadbackMismatch", "The recorded steps or checked declaration of `1` differ from the fresh proof.", {name}]
        ]
        ,
        {name, names}
    ];
    checkReplayContext[env, fresh];
    (* Preserve the original imports, notation, section variables and macro
       definitions. A new compilation must itself declare the requested names. *)
    last = Max[Last[#["Span"]]& /@ Values[origins]];
    result = proofSlice[ToCharacterCode[source, "UTF-8"], {0, last}];
    tail = StringDrop[source, StringLength[result]];
    (* Retain trailing section/namespace terminators, without including
       declarations after the requested proof. *)
    result = If[AllTrue[StringSplit[tail, "\n"], StringMatchQ[StringTrim[#], "" | "end" | ("end " ~~ $leanTacticName)]&], source, result <> "\n"];
    project = handleInfo[h, "ProjectDir"];
    parts = StringSplit[First[modules], "."];
    compiled = Block[{$leanImportSearchPath = handleInfo[h, "SearchPath"]},
        If[ parts =!= {} && leanModuleName[parts] === First[modules] && AllTrue[parts, StringMatchQ[#, RegularExpression["[\\p{L}_][\\p{L}\\p{N}_'!?]*"]]&],
            importLeanText[result, parts, "ProjectDir" -> Replace[project, None -> Automatic], "IncludeInternal" -> True, "LoadExtensions" -> False],
            LeanImportString[result, "ProjectDir" -> Replace[project, None -> Automatic], "IncludeInternal" -> True, "LoadExtensions" -> False]
        ]
    ];
    If[! MatchQ[compiled, _LeanEnvironment], bridgeFailure["LeanTacticExportCheck", "Lean rejected the exported module.", {}]];
    WithCleanup[
        withImportState[
            extractHandle[compiled]
            ,
            Do[
                term = checkedLeanTheorem[compiled, name];
                If[
                    ! MemberQ[handleInfo[$handle, "Imports"], term["Module"]] || Sort[term["Axioms"]] =!= Sort[records[name]["Axioms"]] || ! replayEqualQ[
                        env,
                        fieldTerm[name, "Type"],
                        replayRecord[env, name]["Type"]
                    ],
                    bridgeFailure["LeanTacticExportCheck", "Recompilation changed the statement or assumptions of `1`.", {name}]
                ]
                ,
                {name, names}
            ]
        ]
        ,
        LeanFreeEnvironment[compiled]
    ];
    result
]

(* Refine operates in the current local context. Its holes take the
   additional non-let binders of their own goals, indexed by position in
   this refinement. The same Lean id always denotes the same open goal. *)
unpackTelescope[step_, type_, inherited_] := Block[{current = type, context, count = Length[step["locals"]], binder, local, entry, name, kind},
    context = Table[
        local = step["locals"][[i]];
        kind = Head[current];
        If[kind =!= coreHead[If[TrueQ[local["let"]], "localDefinition", "dependentFunctionType"]], bridgeFailure["TacticTelescope", "Invalid binder `1` of goal `2`.", {i, step["id"]}]];
        name = current[[1]];
        entry = <|"Name" -> name, "Type" -> current[[2]]|>;
        If[ TrueQ[local["let"]],
            AssociateTo[entry, "Value" -> current[[3]]];
            current = current[[4]]
            ,
            binder = current[[4]];
            AssociateTo[entry, "Binder" -> binder];
            current = current[[3]]
        ];
        entry
        ,
        {i, count}
    ];
    <|"Id" -> step["id"], "Case" -> Replace[step["case"], {Null -> None, tag_String :> HoldComplete[tag]}], "Context" -> Drop[context, inherited], "Type" -> current|>
]

closeReplayBinder[body_, entry_, head_] := If[ KeyExistsQ[entry, "Value"],
    Construct[coreHead["localDefinition"], entry["Name"], entry["Type"], entry["Value"], body],
    Construct[coreHead[head], entry["Name"], entry["Type"], body, entry["Binder"]]
]

closedReplayGoal[goal_, count_] := Fold[Function[{type, entry}, closeReplayBinder[type, entry, "dependentFunctionType"]], goal["Type"], Reverse[Take[goal["Context"], -count]]]

rootRefinement[context_, index_ : 1] := Block[{head = coreHead["metavariable"][index], n = Length[context]},
    Do[If[! KeyExistsQ[context[[i]], "Value"], head = Construct[coreHead["application"], head, coreHead["boundVariable"][n - i]]], {i, n}];
    Fold[Function[{body, entry}, closeReplayBinder[body, entry, "lambdaAbstraction"]], head, Reverse[context]]
]

refineOrigin[data_] := StringTrim[ExportString[data /. None -> Null, "RawJSON", "Compact" -> True]]

refineTactic[term_, goals_, text_] := TypeTheoryTactic["Refine", term, goals, "Origin" -> text]

focusTactic[id_String] := TypeTheoryTactic["Focus", id]

(* A data subgoal is checked first as a function of its own locals.
   Its position in the outer let telescope is stable across new binders.
   Apply it to exactly the non-let hypotheses shared with this step. *)
inlineReference[placement_, telescope_] := Fold[
    Function[{head, i}, If[TrueQ[telescope[[i]]["let"]], head, Construct[coreHead["application"], head, coreHead["freeVariable"][-i]]]],
    coreHead["freeVariable"][placement],
    Range[Length[telescope]]
]

(* Rewriting can generate an equality proof needed both in the type of the
   rewritten goal and in its eventual solution. It has already been checked
   when that solution runs. Reuse that assignment, with exactly the shared
   Lean locals in scope. Opening and reabstracting the surrounding telescope
   keeps references under nested binders capture-free. *)
solvedReplayTerms[proof_, seen_, step_, steps_, values_] := Block[{solved = Intersection[Keys[seen], step["children"]], data, context, count, prefix, term, ids, shared, current},
    If[solved === {}, Return[{}, Block]];
    data = tacticProofData[proof];
    Table[
        current = WolframInstitute`TypeTheory`PackageScope`currentGoal[data, seen[child]];
        context = current["Context"];
        count = Length[steps[child]["locals"]];
        prefix = step["inherited"][[First[FirstPosition[step["children"], child]]]];
        If[ KeyExistsQ[values, child],
            term = inlineReference[values[child], Take[steps[child]["locals"], prefix]]
            ,
            ids = Take[Keys[context], -count];
            term = WolframInstitute`TypeTheory`PackageScope`instantiateProofTerm[data, coreHead["metavariable"][seen[child]]];
            If[! FreeQ[term, _WolframInstitute`TypeTheory`PackageScope`metavariable], bridgeFailure["TacticSharedGoal", "The assignment of `1` is still open.", {child}]];
            term = assignmentClosure[term, KeyTake[context, Drop[ids, prefix]], "lambdaAbstraction"];
            shared = Take[ids, prefix];
            term = WolframInstitute`TypeTheory`PackageScope`abstractFreeVariables[term, shared];
            term = WolframInstitute`TypeTheory`PackageScope`instantiateBoundVariables[term, coreHead["freeVariable"] /@ (-Range[prefix])]
        ];
        coreHead["metavariable"][child] -> term
        ,
        {child, solved}
    ]
]

reuseReplayTerms[term_, {}, _, _ : 0] := term

reuseReplayTerms[term_, replacements_, count_, extra_ : 0] := With[{ids = -Range[count]},
    WolframInstitute`TypeTheory`PackageScope`abstractFreeVariables[
        WolframInstitute`TypeTheory`PackageScope`instantiateBoundVariables[term, coreHead["freeVariable"] /@ ids] /. replacements,
        Join[Range[extra], ids]
    ]
]

reuseReplayGoal[goal_, {}, _, _ : 0] := goal

reuseReplayGoal[goal_, replacements_, prefix_, extra_ : 0] := Block[{context, type},
    context = MapIndexed[
        Function[{entry, pos}, MapAt[reuseReplayTerms[#, replacements, prefix + First[pos] - 1, extra]&, entry, List /@ (Key /@ Intersection[Keys[entry], {"Type", "Value"}])]],
        goal["Context"]
    ];
    type = reuseReplayTerms[goal["Type"], replacements, prefix + Length[context], extra];
    Join[goal, <|"Context" -> context, "Type" -> type|>]
]

refineChoices[steps_, ids_, scopes_, prefixes_, holes_, replacements_, total_] := MapThread[
    Function[{id, scope, prefix}, reuseReplayGoal[unpackTelescope[steps[id], replayCore[scope, holes], prefix], replacements, prefix, total - prefix]],
    {ids, scopes, prefixes}
]

checkReplayGoal[env_, actual_, expected_, parent_] := Block[{context = Join[parent, expected["Context"]], wanted = expected["Id"]},
    If[ actual["Id"] =!= wanted || actual["Case"] =!= expected["Case"] || Length[actual["Context"]] =!= Length[context] ||
        ! AllTrue[MapThread[Function[{a, b}, KeyTake[a, Keys[b]] === b], {actual["Context"], context}], TrueQ] || actual["Type"] =!= expected["Type"],
        bridgeFailure["TacticGoalMismatch", "The typed context, case or type of goal `1` differs after refinement.", {wanted}]
    ]
]

(* A rotate, pick_goal or tagged case can focus a non-main goal. A single
   tactic can also solve a witness together with the premise that mentions
   it. Check those assignments in dependency order, preserving goal ids. *)
nextReplayGoal[goals_, steps_] := Block[{eligible},
    eligible = Select[goals, FreeQ[{#["Type"], #["Context"]}, _WolframInstitute`TypeTheory`PackageScope`metavariable]&];
    If[eligible === {}, bridgeFailure["TacticDependencyCycle", "No pending goal has a resolved local context and type.", {}]];
    First[MinimalBy[eligible, steps[#["Id"]]["event"]&]]["Id"]
]

(* A target mentioning a checked inline value is open over a let in
   the surrounding context. Compare both telescopes under those binds. *)
replayTargetQ[env_, actual_, step_] := Block[{count = Length[step["locals"]], all = Length[actual["Context"]], target, expected},
    If[count > all, Return[False, Block]];
    target = closedReplayGoal[actual, count];
    expected = replayCore[step["target"]];
    If[ all === count || target === expected || WolframInstitute`TypeTheory`PackageScope`looseBoundRange[target] === 0,
        replayEqualQ[env, target, expected],
        replayEqualQ[env, closedReplayGoal[actual, all], closedReplayGoal[<|"Type" -> expected, "Context" -> Take[actual["Context"], all - count]|>, all - count]]
    ]
]

inlineGoal[entry_, items_, ids_] := Block[{definitions},
    definitions = MapThread[
        Function[{item, id},
            <|
                "Name" -> With[{name = "LeanLink.value." <> item["id"]},
                    HoldComplete[name]
                ]
                ,
                "Type" -> replayCore[item["target"]]
                ,
                "Value" -> coreHead["metavariable"][id]
            |>
        ]
        ,
        {items, ids}
    ];
    Join[entry, <|"Context" -> Join[definitions, entry["Context"]]|>]
]

replayRefinements[initial_, trace_, source_] := Block[{
    env = initial["Environment"],
    events = trace["events"],
    steps = trace["steps"],
    ids,
    byID,
    byEvent,
    root,
    entry,
    inputs,
    items,
    sizes,
    values,
    total,
    proof,
    origin,
    step,
    goals,
    id,
    actual,
    after,
    seen = <||>,
    idsOpen,
    children,
    new,
    references,
    holes,
    choices,
    expected,
    term,
    action,
    record,
    before,
    replacements,
    links = CreateDataStructure["DynamicArray"]
},
    ids = Lookup[steps, "id"];
    byID = AssociationThread[ids, steps];
    byEvent = AssociationThread[Lookup[events, "event"], events];
    root = First[steps];
    entry = unpackTelescope[root, replayCore[root["target"]], 0];
    origin = refineOrigin[<|"theorem" -> trace["name"], "root" -> trace["root"], "span" -> trace["commandSpan"], "source" -> source|>];
    sizes = inlinePlan[byID, inlineValues[env, steps]];
    inputs = Keys[sizes];
    items = Lookup[byID, inputs];
    values = AssociationThread[inputs, Range[Length[inputs]]];
    action = refineTactic[rootRefinement[entry["Context"], Length[inputs] + 1], inlineGoals[entry, items, Values[sizes], Values[values]], origin];
    proof = replayAction[initial, action, root["id"]];
    goals = proof["CoreGoals"];
    If[Length[goals] =!= Length[inputs] + 1, bridgeFailure["TacticGoalCount", "Failed to introduce the initial Lean goals.", {}]];
    MapThread[Function[{a, b}, checkReplayGoal[env, a, b, {}]], {goals, inlineGoals[entry, items, Values[sizes], inputs]}];
    While[goals =!= {},
        id = nextReplayGoal[goals, byID];
        If[KeyExistsQ[seen, id], bridgeFailure["TacticGoalID", "Goal `1` has already been checked.", {id}]];
        If[ First[goals]["Id"] =!= id,
            proof = replayAction[proof, focusTactic[id], id];
            goals = proof["CoreGoals"]
        ];
        step = byID[id];
        actual = First[goals];
        If[actual["Id"] =!= id || ! replayTargetQ[env, actual, step], bridgeFailure["TacticGoalMismatch", "Goal `1` differs from its Lean target before assignment.", {id}]];
        idsOpen = #["Id"]& /@ Rest[goals];
        children = step["children"];
        total = Length[actual["Context"]];
        replacements = solvedReplayTerms[proof, seen, step, byID, values];
        references = AssociationThread[Join[idsOpen, Keys[seen]], Join[idsOpen, Keys[seen]]];
        new = Select[Range[Length[children]], ! KeyExistsQ[references, children[[#]]]&];
        holes = Join[references, AssociationThread[children[[new]], Range[Length[new]]]];
        choices = refineChoices[byID, children[[new]], step["obligations"][[new]], step["inherited"][[new]], holes, replacements, total];
        expected = refineChoices[byID, children[[new]], step["obligations"][[new]], step["inherited"][[new]], AssociationThread[children, children], replacements, total];
        term = reuseReplayTerms[replayCore[step["assignment"], holes], replacements, Length[step["locals"]], total - Length[step["locals"]]];
        AssociateTo[seen, id -> First[tacticProofData[proof]["Goals"]]];
        record = stepRecord[step, byEvent, Length[proof["Tactics"]] + 1];
        action = refineTactic[term, choices, refineOrigin[record]];
        before = proof;
        proof = replayAction[proof, action, id];
        (* after the origin: a named tactic is recorded with the step and changes nothing of the checked script *)
        If[$namedTactics, With[{named = namedStep[env, trace["name"], byEvent, record, before, proof]}, If[named =!= None, record["Named"] = named]]];
        after = proof["CoreGoals"];
        If[(#["Id"]& /@ after) =!= Join[children[[new]], idsOpen], bridgeFailure["TacticGoalCount", "The goals following `1` are missing or out of order.", {id}]];
        MapThread[Function[{a, b}, checkReplayGoal[env, a, b, actual["Context"]]], {Take[after, Length[new]], expected}];
        links["Append", record];
        goals = after
    ];
    If[Sort[Keys[seen]] =!= Sort[ids], bridgeFailure["TacticGoalID", "Some assignments did not run.", {}]];
    <|"Proof" -> proof, "Steps" -> Normal[links]|>
]

(* === Recovering a recorded proof without starting Lean === *)

(* The TypeTheory reader never asks Lean to execute a recorded command.
   An Origin is an optional string. Only the JSON records written by the
   bridge contribute source information. Keep tactic arguments held. *)
recordedOrigin[HoldComplete[TypeTheoryTactic["Refine", _, _, "Origin" -> text_String]]] := decodedOrigin[text, "Refine"]

recordedOrigin[HoldComplete[TypeTheoryTactic["Focus", selector : (_Integer | _String), "Origin" -> text_String]]] := decodedOrigin[text, "Focus", selector]

decodedOrigin[text_String, name_String, selector_ : None] := Block[{item},
    If[! StringStartsQ[text, "{"], Return[None, Block]];
    item = Quiet[ImportString[text, "RawJSON"]];
    If[! AssociationQ[item], Return[None, Block]];
    If[(name === "Focus") =!= (item["Kind"] === "LeanFocus"), Return[None, Block]];
    If[ name === "Focus" && (item["Selector"] =!= selector || (IntegerQ[selector] && item["Position"] =!= selector)),
        bridgeFailure["TacticMetadata", "The recorded Lean command selects a different goal.", {}]
    ];
    item /. Null -> None
]

recordedOrigin[_] := None

(* Recorded byte offsets are relative to the original module. Only the
   declaration's slice is in the archive. Check the linked spans in that
   slice, in particular after non-ASCII notation. *)
validArchivedLinkQ[link_, bytes_, start_] := Block[{span},
    If[link["SourceEvent"] === None, Return[True, Block]];
    span = link["Span"];
    If[! MatchQ[span, {_Integer, _Integer}], Return[False, Block]];
    span = span - start;
    IntegerQ[link["SourceEvent"]] && StringQ[link["Source"]] && 0 <= First[span] < Last[span] <= Length[bytes] && Take[bytes, {First[span] + 1, Last[span]}] === ToCharacterCode[
        link["Source"],
        "UTF-8"
    ]
]

checkArchivedLinks[origin_, names_] := Block[{links = origin["Steps"], span = origin["Span"], bytes, method = origin["Method"], indices},
    If[ ! MemberQ[{"Refine", "StepLemmas"}, method] || ! StringQ[origin["Source"]] || ! MatchQ[span, {_Integer, _Integer}] || ! MatchQ[links, {__Association}],
        bridgeFailure["TacticMetadata", "The declaration lacks a complete LeanLink source record.", {}]
    ];
    bytes = ToCharacterCode[origin["Source"], "UTF-8"];
    indices = Lookup[links, "TacticIndex"];
    If[ First[span] < 0
    || Last[span] - First[span] =!= Length[bytes]
    || ! AllTrue[links, StringQ[#["Id"]] && StringQ[#["Kind"]] && MatchQ[#["Children"], {___String}]&]
    || ! DuplicateFreeQ[Lookup[links, "Id"]]
    || ! ContainsAll[Lookup[links, "Id"], Catenate[Lookup[links, "Children"]]]
    || ! AllTrue[links, validArchivedLinkQ[#, bytes, First[span]]&]
    || ! AllTrue[indices, IntegerQ[#] && 1 <= # <= Length[names]&]
    || (method === "Refine" && (First[names] =!= "Refine" || indices =!= Rest[Flatten[Position[names, "Refine", {1}]]]))
    || (method === "StepLemmas" && ! AllTrue[indices, MemberQ[{"Apply", "Exact"}, names[[#]]]&]),
        bridgeFailure["TacticMetadata", "The source ranges or tactic indices disagree with the saved proof.", {}]
    ]
]

(* One invocation can produce several Refine actions, with additional
   administrative Focus and Clear steps. Group by the invocation number,
   keeping distinct applications even if their source strings are equal. *)
interactiveCommands[rows_] := Map[
    Function[group,
        If[! Apply[SameQ, Lookup[group, "Source"]], bridgeFailure["TacticMetadata", "Conflicting Lean commands in one refinement.", {}]];
        <|"Source" -> First[group]["Source"], "TacticIndices" -> Lookup[group, "TacticIndex"]|>
    ]
    ,
    GatherBy[rows, #["Group"]&]
]

proofTraceData[held_, saved_ : None] := catchBridgeFailure @ Block[{names, origins, indices, root, linked, interactive, common, record, annotation},
    If[! MatchQ[held, HoldComplete[{___TypeTheoryTactic}]], bridgeFailure["NoTactics", "This theorem has no recorded tactics.", {}]];
    names = Cases[held, TypeTheoryTactic[name : _String | Automatic, ___] :> name, {2}];
    If[Length[names] =!= Count[held, _TypeTheoryTactic, {2}], bridgeFailure["TacticMetadata", "The proof contains an invalid tactic name.", {}]];
    common = <|"Method" -> "TypeTheory", "ActionNames" -> names, "Steps" -> {}, "Commands" -> {}|>;
    annotation = If[AssociationQ[saved], KeyTake[saved, {"Version", "Method", "Name", "Source", "Span", "Steps", "SourceHash", "TraceHash", "Axioms", "Goal", "ProofObject", "InputProof"}], None];
    If[ AssociationQ[saved] && saved["Method"] === "StepLemmas",
        checkArchivedLinks[saved, names];
        Return[Join[common, annotation], Block]
    ];
    origins = Cases[held, action_TypeTheoryTactic :> recordedOrigin[HoldComplete[action]], {2}];
    root = First[origins, None];
    If[ MatchQ[root, KeyValuePattern[{"theorem" -> _String, "source" -> _String, "root" -> _String}]],
        linked = Cases[origins, KeyValuePattern["TacticIndex" -> _Integer]];
        record = <|"Name" -> root["theorem"], "Method" -> "Refine", "Source" -> root["source"], "Span" -> root["span"], "Steps" -> linked|>;
        checkArchivedLinks[record, names];
        If[! MemberQ[Lookup[linked, "Id"], root["root"]], bridgeFailure["TacticMetadata", "The initial goal is missing from this proof.", {}]];
        If[ AssociationQ[saved],
            (* "NamedTactics" -> True adds a "Named" entry to the annotation's steps only: LeanTacticReplay verified it
               when it recorded the proof, whose refinements do not hold it, so it is not compared here *)
            If[! MatchQ[saved["Steps"], {___Association}] || ! AllTrue[Keys[record], If[# === "Steps", KeyDrop[saved[#], "Named"], saved[#]] === record[#]&], bridgeFailure["TacticMetadata", "The theorem annotation and the recorded refinements disagree.", {}]];
            Return[Join[common, annotation], Block]
        ];
        Return[Join[common, record], Block]
    ];
    If[AssociationQ[saved], bridgeFailure["TacticMetadata", "The theorem annotation is missing its initial refinement.", {}]];
    indices = Flatten[Position[origins, KeyValuePattern["Kind" -> ("LeanTactic" | "LeanFocus")], {1}]];
    interactive = origins[[indices]];
    If[interactive === {}, Return[common, Block]];
    If[ ! AllTrue[
        interactive
        ,
        Function[row,
            StringQ[row["Source"]]
            && IntegerQ[row["Group"]]
            && IntegerQ[row["TacticIndex"]]
            && 1 <= row["Group"] <= row["TacticIndex"]
            && Switch[ row["Kind"],
                "LeanFocus",
                    IntegerQ[row["Position"]] && row["Position"] > 0
                ,
                "LeanTactic",
                    MatchQ[row["Children"], {___String}] && AssociationQ[row["Scopes"]] && Sort[Keys[row["Scopes"]]] === Sort[row["Children"]] && AllTrue[
                        Values[row["Scopes"]],
                        MatchQ[#, {(True | False)...}]&
                    ]
            ]
        ]
    ]
    || Lookup[interactive, "TacticIndex"] =!= indices
    || ! OrderedQ[Lookup[interactive, "Group"]],
        bridgeFailure["TacticMetadata", "The recorded command groups disagree with the tactic order.", {}]
    ];
    Join[common, <|"Method" -> "Interactive", "Steps" -> Select[interactive, #["Kind"] === "LeanTactic"&], "Commands" -> interactiveCommands[interactive]|>]
]

recordedProofTrace[proof_TypeTheoryProof] := With[{actions = proof["Tactics"]},
    proofTraceData[HoldComplete[actions]]
]

recordedProofTrace[env_TypeTheoryEnvironment, name_] := catchBridgeFailure @ Block[{record, saved, annotation},
    record = replayRecord[env, name];
    If[! AssociationQ[record] || record["Kind"] =!= "Theorem", bridgeFailure["TheoremExpected", "There is no theorem named `1` in this environment.", {HoldForm[name]}]];
    annotation = Lookup[record, "Annotation", None];
    saved = If[AssociationQ[annotation], Lookup[annotation, "LeanLink", None], None];
    If[saved =!= None && (! AssociationQ[saved] || saved["Version"] =!= 1 || saved["Name"] =!= name), bridgeFailure["TacticMetadata", "This LeanLink record does not identify the requested theorem.", {}]];
    proofTraceData[Lookup[record, "Tactics", None], saved]
]
