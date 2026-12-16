(* Run one module per kernel. See README.md for inputs and memory limits. *)

Do[
    With[{dir = Environment[key]},
        If[StringQ[dir] && dir =!= "", PacletDirectoryLoad[dir]]
    ]
    ,
    {key, {"TYPE_THEORY_DIR", "LEANLINK_DIR"}}
]

Needs["WolframInstitute`TypeTheory`"]

Needs["Wolfram`LeanLink`"]

fixtureDirectory = DirectoryName[$InputFileName]

require[test_, label_String] := If[! TrueQ[test], Throw[Failure["ReplayCheck", <|"Check" -> label|>], $fixtureTag]]

checkLink[bytes_, link_] := With[{span = link["Span"]},
    MatchQ[span, {_Integer, _Integer}] && 0 <= First[span] < Last[span] <= Length[bytes] && FromCharacterCode[Take[bytes, {First[span] + 1, Last[span]}], "UTF-8"] === link["Source"]
]

checkProof[lean_, replay_, name_, bytes_] := Block[{p = replay["Proofs"][name], env = replay["Environment"], steps, linked, axioms, actions, events, byIndex, expanded},
    require[MatchQ[p["Proof"], TypeTheoryProof[_Association]] && p["Proof"]["Goals"] === {} && ! KeyExistsQ[p["Proof"]["Environment"], name], name <> " target absent and proof closed"];
    axioms = Sort[p["Axioms"]];
    require[MatchQ[p["KernelCheck"], _Success] && axioms === Sort[lean[name]["Axioms"]] && Complement[axioms, {"propext", "Classical.choice", "Quot.sound"}] === {}, name <> " kernel and assumptions"];
    steps = p["Steps"];
    linked = Select[steps, IntegerQ[#["SourceEvent"]]&];
    events = p["Trace"]["events"];
    byIndex = AssociationThread[Lookup[events, "event"], events];
    expanded = Flatten[Lookup[#, "Expansion", {}]& /@ steps];
    require[ContainsAll[Keys[byIndex], expanded] && AllTrue[expanded, ! TrueQ[byIndex[#]["original"]]&], name <> " generated event references"];
    (* Inspect the stored script without converting a potentially shared proof to display form. *)
    actions = With[{n = name},
        WolframInstitute`TypeTheory`PackageScope`constantRecord[env, HoldComplete[n]]["Tactics"]
    ];
    require[
        KeyExistsQ[env, name] && actions === With[{tactics = p["Tactics"]},
            HoldComplete[tactics]
        ] && steps === p["Annotation"]["LeanLink"]["Steps"]
        ,
        name <> " declaration readback"
    ];
    require[
        Length[steps] > 0 && DuplicateFreeQ[Lookup[steps, "Id"]] && Length[linked] === Length[steps] && AllTrue[
            linked
            ,
            Function[step,
                With[{event = byIndex[step["SourceEvent"]]},
                    TrueQ[event["original"]] && event["source"] === step["Source"] && event["span"] === step["Span"] && checkLink[bytes, step]
                ]
            ]
        ]
        ,
        name <> " source links"
    ];
    If[ p["Method"] === "Refine",
        require[p["Proof"]["CoreGoals"] === {} && Count[actions, TypeTheoryTactic["Refine", ___], {2}] === Length[steps] + 1, name <> " one refinement for the root and each assignment"]
    ];
    <|
        "Name" -> name,
        "CommandSpan" -> p["Trace"]["commandSpan"],
        "Method" -> p["Method"],
        "Axioms" -> axioms,
        "Assignments" -> Length[steps],
        "SourceLinks" -> Length[linked],
        "ProofHash" -> Hash[{actions, p["Annotation"]}, "SHA256", "HexString"],
        "TraceHash" -> Hash[p["Trace"], "SHA256", "HexString"],
        "SourceKinds" -> Union[byIndex[#["SourceEvent"]]["kind"]& /@ linked],
        "AuthoredKinds" -> Union[#["kind"]& /@ Select[events, TrueQ[#["original"]]&]],
        "GeneratedEvents" -> Length[expanded]
    |>
]

runFixture[module_, project_] := Catch[
    Block[{file, bytes, source, expected, lean, replay, generated, elapsed, recheck, rows},
        require[StringQ[module] && StringMatchQ[module, LetterCharacter..], "supply a module name"];
        require[StringQ[project] && DirectoryQ[project], "supply a built Mathlib project"];
        file = FileNameJoin[{fixtureDirectory, module <> ".lean"}];
        require[FileExistsQ[file], "fixture file"];
        bytes = Normal[ReadByteArray[file]];
        source = FromCharacterCode[bytes, "UTF-8"];
        expected = StringCases[source, RegularExpression["(?m)^theorem (head_\\S+)\\s"] :> "BridgeExercise.$1"];
        require[Length[expected] > 0 && DuplicateFreeQ[expected], "declaration list"];
        lean = LeanImportString[source, "ProjectDir" -> project, "LoadExtensions" -> False];
        require[MatchQ[lean, _LeanEnvironment], "compile fixture"];
        WithCleanup[
            {elapsed, replay} = AbsoluteTiming[LeanTacticReplay[lean, All]];
            If[FailureQ[replay], Throw[replay, $fixtureTag]];
            require[AssociationQ[replay] && Sort[Keys[replay["Proofs"]]] === Sort[expected], "exact proof set"];
            rows = checkProof[lean, replay, #, bytes]& /@ expected;
            {recheck, generated} = AbsoluteTiming[TypeTheoryToLean[replay["Environment"], expected, "ProofStyle" -> "Tactics", "LeanEnvironment" -> lean]];
            If[FailureQ[generated], Throw[generated, $fixtureTag]];
            require[generated === source, "exact Lean source after recompilation"];
            <|
                "Module" -> module,
                "SourceHash" -> FileHash[file, "SHA256", "HexString"],
                "Records" -> rows,
                "ReplayedSeconds" -> elapsed,
                "ExportSeconds" -> recheck,
                "Recompiled" -> True,
                "Constants" -> Length[replay["Environment"]]
            |>
            ,
            LeanFreeEnvironment[lean]
        ]
    ]
    ,
    $fixtureTag
]

report = MemoryConstrained[TimeConstrained[runFixture[Environment["LEANLINK_FIXTURE"], Environment["LEANLINK_PROJECT"]], 255, Failure["TimeLimit", <||>]], 4 * 2^30, Failure["MemoryLimit", <||>]]

If[ ! AssociationQ[report] || ! TrueQ[report["Recompiled"]],
    Print[report];
    Exit[1]
]

(* RawJSON returns a string of UTF-8 bytes. Print characters once so that
   guillemets in quoted Lean syntax names survive the console encoding. *)
encoded = ExportString[report, "RawJSON", "Compact" -> True]

Print[FromCharacterCode[ToCharacterCode[encoded], "UTF-8"]]

Exit[0]
