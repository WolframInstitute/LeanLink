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

withEquationProof[object_, action_] := catchBridgeFailure @ Block[{symbolic = ProofToLean[object], source, lean, names, $replayEquationLinks},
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
            seed = checkedReplayDependencies[seed, cone, todo];
            (* Independent Refine proofs all start in the same checked
               environment. Check their declarations as one batch. A step
               lemma proof also introduces definitions of its own. *)
            peers = <||>;
            Do[
                prepared = prepareReplay[seed, records[name], terms[name], method, sources[terms[name]["Module"]]];
                If[prepared["Method"] === "Refine", AssociateTo[peers, name -> prepared], seed = declareReplays[prepared["Proof"]["Environment"], <|name -> prepared|>]];
                AssociateTo[results, name -> prepared]
                ,
                {name, ready}
            ];
            If[peers =!= <||>, seed = declareReplays[seed, peers]];
            todo = Select[todo, ! KeyExistsQ[results, #]&]
        ];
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

replayAction[proof_, tactic_, id_] := With[{after = tactic[proof]},
    If[! MatchQ[after, TypeTheoryProof[_Association]], Throw[Failure["TacticStepRejected", <|"Goal" -> id, "Reason" -> If[FailureQ[after], First[after], "InvalidProofState"]|>], $bridgeTag]];
    after
]

prepareReplay[env_, trace_, term_, requested_, source_] := Block[{name = trace["name"], $currentConstant = trace["name"], statement, levels = trace["universes"], result, proof, method, bytes, original, seed, steps, initial, annotation},
    If[KeyExistsQ[env, name], bridgeFailure["TacticTargetPresent", "The theorem `1` must be absent before replay.", {name}]];
    statement = fieldTerm[name, "Type"];
    If[ ! replayEqualQ[env, statement, replayCore[trace["type"]]] || levels =!= universeParameters[name],
        bridgeFailure["TacticStatement", "The elaborated statement of `1` differs from the original Lean declaration.", {name}]
    ];
    initial = initialReplay[env, statement, levels];
    method = Replace[requested, Automatic :> If[MemberQ[initial["Properties"], "CoreGoals"], "Refine", "StepLemmas"]];
    bytes = ToCharacterCode[source, "UTF-8"];
    original = proofSlice[bytes, trace["commandSpan"]];
    result = Switch[ method,
        "Refine",
            replayRefinements[initial, trace, original]
        ,
        "StepLemmas",
            replayLemmas[env, statement, trace]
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
    If[AssociationQ[$replayEquationLinks] && KeyExistsQ[$replayEquationLinks, name], annotation["LeanLink", "ProofObject"] = $replayEquationLinks[name]];
    Join[term, <|"Name" -> name, "Method" -> method, "Proof" -> proof, "Tactics" -> proof["Tactics"], "Steps" -> steps, "Trace" -> trace, "Source" -> original, "Annotation" -> annotation|>]
]

declareReplays[seed_, proofs_] := Block[{declarations, checked},
    declarations = KeyValueMap[
        Function[{name, p}, Construct[TypeTheoryTheorem, name, tacticProofData[p["Proof"]]["Statement"], p["Proof"], "UniverseParameters" -> p["Trace"]["universes"], "Annotation" -> p["Annotation"]]],
        proofs
    ];
    checked = TypeTheoryEnvironment[seed, declarations, Sequence @@ batchOptions[]];
    If[ ! MatchQ[checked, TypeTheoryEnvironment[_Symbol]],
        Throw[Failure["TacticDeclaration", <|"Names" -> Keys[proofs], "Reason" -> If[FailureQ[checked], First[checked], "InvalidEnvironment"]|>], $bridgeTag]
    ];
    Do[
        If[! KeyExistsQ[checked, name] || checked[name]["Tactics"] =!= proofs[name]["Tactics"], bridgeFailure["TacticDeclaration", "The checked tactics of `1` did not match the replay.", {name}]],
        {name, Keys[proofs]}
    ];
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
stepRecord[step_, events_, index_] := Block[{event = events[step["event"]], origin, kind, parent},
    origin = event;
    While[! TrueQ[origin["original"]] && KeyExistsQ[events, origin["parent"]],
        parent = events[origin["parent"]];
        If[parent["event"] >= origin["event"], bridgeFailure["TacticEventCycle", "Circular tactic provenance.", {}]];
        origin = parent
    ];
    kind = event["kind"];
    If[kind === "null" && KeyExistsQ[events, event["parent"]] && events[event["parent"]]["kind"] === "Lean.Parser.Tactic.rewriteSeq", kind = "Lean.Parser.Tactic.rwRule"];
    <|
        "Id" -> step["id"],
        "Case" -> Replace[step["case"], Null -> None],
        "Event" -> event["event"],
        "Kind" -> kind,
        "SourceEvent" -> If[TrueQ[origin["original"]], origin["event"], None],
        "Source" -> origin["source"],
        "Span" -> origin["span"],
        "Children" -> step["children"],
        "TacticIndex" -> index
    |>
]

lemmaArgument[heads_, table_, id_] := Block[{pending = {id}, done = <||>, active = <||>, k, args},
    While[pending =!= {},
        k = First[pending];
        args = table[k]["parameters"];
        Which[
            KeyExistsQ[done, k],
                pending = Rest[pending]
            ,
            AllTrue[args, KeyExistsQ[done, #]&],
                AssociateTo[done, k -> (surfaceConstruct @@ Prepend[Lookup[done, args], heads[k]])];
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
    done[id]
]

replayLemmas[env_, statement_, trace_] := Block[{
    steps = trace["steps"],
    events = trace["events"],
    levels = trace["universes"],
    ids,
    byID,
    byEvent,
    names,
    heads,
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
    declarations = Function[s, Construct[TypeTheoryDefinition, names[s["id"]], Typed[replayCore[s["lifted"]], replayCore[s["liftedType"]]], "UniverseParameters" -> levels]] /@ steps;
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
    result = Function[s, Join[stepRecord[s, byEvent, Lookup[indices, s["id"], None]], <|"Lemma" -> names[s["id"]]|>]] /@ steps;
    <|"Proof" -> proof, "Steps" -> result|>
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
    replay = LeanTacticReplay[lean, names, Method -> First[methods]];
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
            importLeanText[result, parts, "ProjectDir" -> Replace[project, None -> Automatic], "IncludeInternal" -> True],
            LeanImportString[result, "ProjectDir" -> Replace[project, None -> Automatic], "IncludeInternal" -> True]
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

rootRefinement[context_] := Block[{head = coreHead["metavariable"][1], n = Length[context]},
    Do[If[! KeyExistsQ[context[[i]], "Value"], head = Construct[coreHead["application"], head, coreHead["boundVariable"][n - i]]], {i, n}];
    Fold[Function[{body, entry}, closeReplayBinder[body, entry, "lambdaAbstraction"]], head, Reverse[context]]
]

refineOrigin[data_] := StringTrim[ExportString[data /. None -> Null, "RawJSON", "Compact" -> True]]

refineTactic[term_, goals_, text_] := TypeTheoryTactic["Refine", term, goals, "Origin" -> text]

focusTactic[id_String] := TypeTheoryTactic["Focus", id]

(* Rewriting can generate an equality proof needed both in the type of the
   rewritten goal and in its eventual solution. It has already been checked
   when that solution runs. Reuse that assignment, with exactly the shared
   Lean locals in scope. Opening and reabstracting the surrounding telescope
   keeps references under nested binders capture-free. *)
solvedReplayTerms[proof_, seen_, step_, steps_] := Block[{solved = Intersection[Keys[seen], step["children"]], data, context, count, prefix, term, ids, shared, current},
    If[solved === {}, Return[{}, Block]];
    data = tacticProofData[proof];
    Table[
        current = WolframInstitute`TypeTheory`PackageScope`currentGoal[data, seen[child]];
        context = current["Context"];
        count = Length[steps[child]["locals"]];
        prefix = step["inherited"][[First[FirstPosition[step["children"], child]]]];
        ids = Take[Keys[context], -count];
        term = WolframInstitute`TypeTheory`PackageScope`instantiateProofTerm[data, coreHead["metavariable"][seen[child]]];
        If[! FreeQ[term, _WolframInstitute`TypeTheory`PackageScope`metavariable], bridgeFailure["TacticSharedGoal", "The assignment of `1` is still open.", {child}]];
        term = assignmentClosure[term, KeyTake[context, Drop[ids, prefix]], "lambdaAbstraction"];
        shared = Take[ids, prefix];
        term = WolframInstitute`TypeTheory`PackageScope`abstractFreeVariables[term, shared];
        term = WolframInstitute`TypeTheory`PackageScope`instantiateBoundVariables[term, coreHead["freeVariable"] /@ (-Range[prefix])];
        coreHead["metavariable"][child] -> term
        ,
        {child, solved}
    ]
]

reuseReplayTerms[term_, {}, _] := term

reuseReplayTerms[term_, replacements_, count_] := With[{ids = -Range[count]},
    WolframInstitute`TypeTheory`PackageScope`abstractFreeVariables[WolframInstitute`TypeTheory`PackageScope`instantiateBoundVariables[term, coreHead["freeVariable"] /@ ids] /. replacements, ids]
]

reuseReplayGoal[goal_, {}, _] := goal

reuseReplayGoal[goal_, replacements_, prefix_] := Block[{context, type},
    context = MapIndexed[
        Function[{entry, pos}, MapAt[reuseReplayTerms[#, replacements, prefix + First[pos] - 1]&, entry, List /@ (Key /@ Intersection[Keys[entry], {"Type", "Value"}])]],
        goal["Context"]
    ];
    type = reuseReplayTerms[goal["Type"], replacements, prefix + Length[context]];
    Join[goal, <|"Context" -> context, "Type" -> type|>]
]

refineChoices[steps_, ids_, scopes_, prefixes_, holes_, replacements_] := MapThread[
    Function[{id, scope, prefix}, reuseReplayGoal[unpackTelescope[steps[id], replayCore[scope, holes], prefix], replacements, prefix]],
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

replayRefinements[initial_, trace_, source_] := Block[{
    env = initial["Environment"],
    events = trace["events"],
    steps = trace["steps"],
    ids,
    byID,
    byEvent,
    root,
    entry,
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
    replacements,
    links = CreateDataStructure["DynamicArray"]
},
    ids = Lookup[steps, "id"];
    byID = AssociationThread[ids, steps];
    byEvent = AssociationThread[Lookup[events, "event"], events];
    root = First[steps];
    entry = unpackTelescope[root, replayCore[root["target"]], 0];
    origin = refineOrigin[<|"theorem" -> trace["name"], "root" -> trace["root"], "span" -> trace["commandSpan"], "source" -> source|>];
    action = refineTactic[rootRefinement[entry["Context"]], {entry}, origin];
    proof = replayAction[initial, action, root["id"]];
    goals = proof["CoreGoals"];
    If[! MatchQ[goals, {_Association}], bridgeFailure["TacticGoalCount", "Failed to introduce the initial Lean goal.", {}]];
    checkReplayGoal[env, First[goals], entry, {}];
    While[goals =!= {},
        id = nextReplayGoal[goals, byID];
        If[KeyExistsQ[seen, id], bridgeFailure["TacticGoalID", "Goal `1` has already been checked.", {id}]];
        If[ First[goals]["Id"] =!= id,
            proof = replayAction[proof, focusTactic[id], id];
            goals = proof["CoreGoals"]
        ];
        step = byID[id];
        actual = First[goals];
        If[ actual["Id"] =!= id || Length[actual["Context"]] < Length[step["locals"]] || ! replayEqualQ[env, closedReplayGoal[actual, Length[step["locals"]]], replayCore[step["target"]]],
            bridgeFailure["TacticGoalMismatch", "Goal `1` differs from its Lean target before assignment.", {id}]
        ];
        idsOpen = #["Id"]& /@ Rest[goals];
        children = step["children"];
        replacements = solvedReplayTerms[proof, seen, step, byID];
        references = AssociationThread[Join[idsOpen, Keys[seen]], Join[idsOpen, Keys[seen]]];
        new = Select[Range[Length[children]], ! KeyExistsQ[references, children[[#]]]&];
        holes = Join[references, AssociationThread[children[[new]], Range[Length[new]]]];
        choices = refineChoices[byID, children[[new]], step["obligations"][[new]], step["inherited"][[new]], holes, replacements];
        expected = refineChoices[byID, children[[new]], step["obligations"][[new]], step["inherited"][[new]], AssociationThread[children, children], replacements];
        term = reuseReplayTerms[replayCore[step["assignment"], holes], replacements, Length[step["locals"]]];
        AssociateTo[seen, id -> First[tacticProofData[proof]["Goals"]]];
        record = stepRecord[step, byEvent, Length[proof["Tactics"]] + 1];
        action = refineTactic[term, choices, refineOrigin[record]];
        proof = replayAction[proof, action, id];
        after = proof["CoreGoals"];
        If[(#["Id"]& /@ after) =!= Join[children[[new]], idsOpen], bridgeFailure["TacticGoalCount", "The goals following `1` are missing or out of order.", {id}]];
        MapThread[Function[{a, b}, checkReplayGoal[env, a, b, actual["Context"]]], {Take[after, Length[new]], expected}];
        links["Append", record];
        goals = after
    ];
    If[Sort[Keys[seen]] =!= Sort[ids], bridgeFailure["TacticGoalID", "Some assignments did not run.", {}]];
    <|"Proof" -> proof, "Steps" -> Normal[links]|>
]
