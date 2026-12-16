BeginTestSection["TacticInputs"]

Needs["WolframInstitute`TypeTheory`"]

$indexSource = Import[FileNameJoin[{Wolfram`LeanLink`Private`$PacletRoot, "Tests", "Fixtures", "TacticInputs.lean"}], "Text", CharacterEncoding -> "UTF-8"]

$indexLean = LeanImportString[$indexSource]

$indexNames = {"dependentIndex", "dependentArgument", "ordinaryProof", "multistep", "localValue", "underBinder", "linkedValues", "repeatedProof", "repeatedValue", "nestedArgument", "heterogeneous"}

VerificationTest[
    $inputBatch = LeanTacticReplay[$indexLean, All];
    AssociationQ[$inputBatch]
    && Keys[$inputBatch["Proofs"]] === $indexNames
    && AllTrue[
        $indexNames
        ,
        Function[name,
            With[{p = $inputBatch["Proofs"][name]},
                p["Proof"]["Goals"] === {} && ! KeyExistsQ[p["Proof"]["Environment"], name] && p["Axioms"] === {} && MatchQ[p["KernelCheck"], _Success] && p["Tactics"] === $inputBatch["Environment"][name]["Tactics"]
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "Dependent-application-uses-the-checked-value-of-the-inner-tactic"
]

VerificationTest[
    Block[{steps = $inputBatch["Proofs"]["dependentIndex"]["Steps"], values},
        values = Select[steps, #["Source"] === "chooseIndex i"&];
        Length[steps] === 5 && Length[values] === 2 && DuplicateFreeQ[Lookup[values, "Id"]] && DuplicateFreeQ[Lookup[values, "Span"]] && AllTrue[values, IntegerQ[#["TacticIndex"]]&]
    ]
    ,
    True
    ,
    TestID -> "Two-uses-of-the-same-index-keep-independent-event-and-source-links"
]

VerificationTest[
    Block[{trace = $inputBatch["Proofs"]["dependentIndex"]["Trace"], changed},
        changed = ReplacePart[trace, {Key["steps"], 3, Key["inlined"]} -> {}];
        changed =!= trace && MatchQ[LeanTacticReplay[$indexLean, "dependentIndex", "Trace" -> changed], Failure["TacticTraceMismatch", _]]
    ]
    ,
    True
    ,
    TestID -> "Removing-an-inline-value-link-cannot-reuse-the-original-theorem"
]

If[ MemberQ[TypeTheoryProof[1 == 1]["Properties"], "CoreGoals"],
    VerificationTest[
        Block[{p = $inputBatch["Proofs"]["dependentIndex"], script, data, start, positions, changed, verdict},
            data = First[p["Proof"]];
            script = p["Tactics"];
            positions = Lookup[Select[p["Steps"], #["Source"] === "chooseIndex i"&], "TacticIndex"];
            start = WolframInstitute`TypeTheory`PackageScope`newProofState[data["Environment"], data["Statement"], data["UniverseParameters"]];
            (* Both i and j have type Fin n. Replacing the second use by
               j must fail when Fin.ext consumes h, even with no change
               to the stored theorem or its enclosing assignment. *)
            changed = ReplacePart[script, {Last[positions], 2} -> WolframInstitute`TypeTheory`PackageScope`boundVariable[1]];
            verdict = Fold[If[FailureQ[#1], #1, #2[#1]]&, start, changed];
            DuplicateFreeQ[positions] && changed =!= script && MatchQ[verdict, Failure["TypeMismatch", _]]
        ]
        ,
        True
        ,
        TestID -> "An-index-of-the-right-type-but-the-wrong-value-fails-at-use"
    ]
]

VerificationTest[
    AllTrue[
        {"repeatedProof", "repeatedValue"}
        ,
        Function[name,
            Block[{entry = $inputBatch["Proofs"][name], links, parts},
                links = First[entry["Trace"]["steps"]]["inlined"];
                parts = Select[entry["Steps"], MemberQ[links, #["Id"]]&];
                Length[links] === 2 && Length[parts] === 2 && DuplicateFreeQ[Lookup[parts, "Id"]] && DuplicateFreeQ[Lookup[parts, "Span"]] && Length[DeleteDuplicates[Lookup[parts, "Source"]]] === 1
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "Equal-expressions-keep-both-authored-subproofs"
]

VerificationTest[
    AllTrue[
        {"multistep", "localValue", "underBinder", "linkedValues", "nestedArgument", "heterogeneous"}
        ,
        Function[name,
            With[{p = $inputBatch["Proofs"][name]},
                Length[p["Steps"]] >= 3 && AllTrue[p["Steps"], IntegerQ[#["TacticIndex"]] && StringQ[#["Source"]]&]
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "Each-tactic-building-a-dependent-argument-has-a-checked-position"
]

VerificationTest[
    TypeTheoryToLean[$inputBatch["Environment"], $indexNames, "ProofStyle" -> "Tactics", "LeanEnvironment" -> $indexLean] === $indexSource,
    True,
    TestID -> "Nested-data-assignments-survive-source-recompilation"
]

LeanFreeEnvironment[$indexLean]

Clear[$indexSource, $indexLean, $indexNames, $inputBatch]

EndTestSection[]
