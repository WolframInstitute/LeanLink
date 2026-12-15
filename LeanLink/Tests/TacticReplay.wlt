BeginTestSection["TacticReplay"]

Needs["WolframInstitute`TypeTheory`"]

Get[FileNameJoin[{Wolfram`LeanLink`Private`$PacletRoot, "Tests", "Fixtures", "TacticProof.wl"}]]

VerificationTest[
    $replayed = LeanTacticReplay[$proofLean, $proofNames, Method -> "StepLemmas"];
    AssociationQ[$replayed] && Keys[$replayed["Proofs"]] === $proofNames && AllTrue[
        $proofNames
        ,
        Function[name,
            With[{p = $replayed["Proofs"][name]},
                p["Proof"]["Goals"] === {}
                && ! KeyExistsQ[p["Proof"]["Environment"], name]
                && MatchQ[p["KernelCheck"], _Success]
                && p["Method"] === "StepLemmas"
                && ! MemberQ[p["Axioms"], "sorryAx"]
                && MatchQ[p["Tactics"], {__TypeTheoryTactic}]
                && p["Tactics"] === $replayed["Environment"][name]["Tactics"]
                && AllTrue[p["Steps"], IntegerQ[#["TacticIndex"]]&]
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "Step-rule-proofs-start-with-the-target-absent-and-close-in-both-kernels"
]

replayRow[name_] := $replayed["Proofs"][name]["Trace"]

VerificationTest[
    {
        Length[First[replayRow["twoTactics"]["steps"]]["children"]]
        ,
        Length[First[replayRow["splitEquation"]["steps"]]["children"]]
        ,
        AllTrue[
            {"recursiveProof", "recursiveSimp", "recursiveSection"}
            ,
            Function[name,
                Block[{row = replayRow[name], steps},
                    steps = row["steps"];
                    First[steps]["recursive"] && AnyTrue[Rest[steps], #["recursivePremises"] =!= {}&] && FreeQ[Wolfram`LeanLink`Private`replayConstants[row], name]
                ]
            ]
        ]
    }
    ,
    {2, 3, True}
    ,
    TestID -> "Term-context-and-recursion-rules-use-branches-without-the-original-theorem"
]

VerificationTest[
    Function[name,
        With[{steps = replayRow[name]["steps"]},
            {First[steps]["children"] === Lookup[Rest[steps], "id"], Lookup[Rest[steps], "case"], ! MemberQ[Lookup[First[steps]["obligations"], "wxfHex"], ""]}
        ]
    ] /@ {"inductionInline", "inductionZeroFirst"}
    ,
    {{True, {"succ", "zero"}, True}, {True, {"zero", "succ"}, True}}
    ,
    TestID -> "Tagged-induction-keeps-both-authored-orders-and-typed-links"
]

VerificationTest[
    With[{later = First[replayRow["laterGoal"]["steps"]], first = First[replayRow["witnessFirst"]["steps"]]},
        {
            Lookup[later["obligations"], "holes"] === {{Last[later["children"]]}, {}},
            Lookup[first["obligations"], "holes"] === {{}, {First[first["children"]]}},
            later["parameters"] === Reverse[later["children"]],
            first["parameters"] === first["children"]
        }
    ]
    ,
    {True, True, True, True}
    ,
    TestID -> "Witness-dependency-by-id-in-either-goal-order"
]

VerificationTest[
    {
        Length[replayRow["calcProof"]["steps"]],
        Length[First[replayRow["calcProof"]["steps"]]["inlined"]],
        Length[replayRow["convProof"]["steps"]],
        Length[replayRow["simpDischarge"]["evidence"]],
        $replayed["Proofs"]["plugin"]["Steps"][[1]]["Source"]
    }
    ,
    {3, 2, 5, 1, "myClosure"}
    ,
    TestID -> "Inlined-subproofs-simp-discharge-and-custom-syntax-have-evidence"
]

VerificationTest[
    Block[{row = replayRow["inductionInline"], ids, altered},
        ids = First[row["steps"]]["children"];
        altered = ReplacePart[row, {Key["steps"], 1, Key["children"]} -> Reverse[ids]];
        MatchQ[LeanTacticReplay[$proofLean, "inductionInline", "Trace" -> altered], Failure["TacticTraceMismatch", _]]
    ]
    ,
    True
    ,
    TestID -> "Changed-branch-links-fail-with-the-original-theorem-intact"
]

changedTraceRejected[row_, path_, replacement_] := MatchQ[
    Wolfram`LeanLink`Private`catchBridgeFailure[Wolfram`LeanLink`Private`compareTrace[ReplacePart[row, path -> replacement], <|row["name"] -> row|>]],
    Failure["TacticTraceMismatch", _]
]

VerificationTest[
    Block[{row = replayRow["inductionInline"], ids, path, simp = replayRow["simpDischarge"], dep = replayRow["laterGoal"]},
        ids = First[row["steps"]]["children"];
        path = {Key["steps"], 1, Key["children"]};
        {
            changedTraceRejected[row, path, Most[ids]],
            changedTraceRejected[row, path, {First[ids], First[ids]}],
            changedTraceRejected[row, {Key["steps"], 2, Key["target"]}, Last[row["steps"]]["target"]],
            changedTraceRejected[row, {Key["events"], 1, Key["span"]}, {0, 0}],
            changedTraceRejected[row, {Key["steps"], 2, Key["locals"]}, {}],
            changedTraceRejected[simp, {Key["evidence"]}, {}],
            changedTraceRejected[dep, {Key["steps"], 1, Key["obligations"], 1, Key["holes"]}, {}],
            changedTraceRejected[dep, {Key["steps"], 1, Key["obligations"], 2, Key["holes"]}, {First[First[dep["steps"]]["children"]]}]
        }
    ]
    ,
    ConstantArray[True, 8]
    ,
    TestID -> "Reject-missing-duplicate-stale-or-cyclic-steps-and-missing-simp-evidence"
]

VerificationTest[
    {
        First[LeanTacticReplay[$proofLean, "admitted"]],
        First[LeanTacticReplay[$proofLean, "hiddenAdmission"]],
        First[LeanTacticReplay[$proofLean, "plainTerm"]],
        First[LeanTacticReplay[$proofLean, "doesNotExist"]],
        First[LeanTacticReplay[$proofLean, "plugin", "Environment" -> $replayed["Environment"]]]
    }
    ,
    {"LeanAdmission", "LeanAdmission", "NoTacticProof", "LeanTheoremExpected", "TacticTargetPresent"}
    ,
    TestID -> "Term-proofs-missing-targets-admissions-and-preloaded-answers-reject"
]

VerificationTest[
    Block[{lean = LeanImportString["theorem leftPart : True := by trivial\ntheorem rightPart : True := by exact leftPart\ntheorem asTerm : True := True.intro"], batch, one},
        WithCleanup[
            batch = LeanTacticReplay[lean, All];
            one = LeanTacticReplay[lean["rightPart"]];
            {Sort[Keys[batch["Proofs"]]], one["Proof"]["Goals"], one["Tactics"] === batch["Proofs"]["rightPart"]["Tactics"]}
            ,
            LeanFreeEnvironment[lean]
        ]
    ]
    ,
    {{"leftPart", "rightPart"}, {}, True}
    ,
    TestID -> "All-selects-tactic-proofs-in-the-source-module-and-the-term-form-agrees"
]

VerificationTest[
    Block[{lean = LeanImportString["theorem visible : True := by trivial\ntheorem excluded : False := by sorry", "Filter" -> "visible"]},
        WithCleanup[Keys[LeanTacticReplay[lean, All]["Proofs"]], LeanFreeEnvironment[lean]]
    ]
    ,
    {"visible"}
    ,
    TestID -> "All-respects-the-environment-name-filter"
]

VerificationTest[
    Block[{text, lean, first, second, base, fake, altered, exported},
        text = "theorem baseFact : True := by trivial\ntheorem dependentFact : True := by exact baseFact";
        lean = LeanImportString[text];
        WithCleanup[
            first = LeanTacticReplay[lean, "baseFact"];
            second = LeanTacticReplay[lean, "dependentFact", "Environment" -> first["Environment"]];
            exported = TypeTheoryToLean[second["Environment"], "dependentFact", "ProofStyle" -> "Tactics", "LeanEnvironment" -> lean];
            base = LeanToTypeTheory[lean, "True"];
            fake = TypeTheoryEnvironment[base, {TypeTheoryAxiom["baseFact", "True"]}];
            (* The target theorem and its script stay byte-for-byte intact.
               Only an earlier theorem is silently promoted to an axiom. *)
            altered = TypeTheoryEnvironment[TypeTheoryEnvironment[], Normal[second["Environment"]] /. HoldPattern[TypeTheoryTheorem["baseFact", ___]] :> TypeTheoryAxiom["baseFact", "True"]];
            {
                exported === text,
                altered["dependentFact"]["Tactics"] === second["Tactics"],
                First[LeanTacticReplay[lean, "dependentFact", "Environment" -> fake]],
                First[TypeTheoryToLean[altered, "dependentFact", "ProofStyle" -> "Tactics", "LeanEnvironment" -> lean]]
            }
            ,
            LeanFreeEnvironment[lean]
        ]
    ]
    ,
    {True, True, "TacticDependencyMismatch", "TacticDependencyMismatch"}
    ,
    TestID -> "Accept-a-replayed-dependency-but-reject-substituting-an-axiom-on-import-and-export"
]

VerificationTest[
    AllTrue[
        Values[$replayed["Proofs"]]
        ,
        Function[p,
            Block[{events = AssociationThread[Lookup[p["Trace"]["events"], "event"], p["Trace"]["events"]]},
                AllTrue[
                    p["Steps"]
                    ,
                    Function[link,
                        KeyExistsQ[events, link["Event"]] && (
                            link["SourceEvent"] === None || With[{source = events[link["SourceEvent"]]},
                                TrueQ[source["original"]] && link["Source"] === source["source"] && link["Span"] === source["span"]
                            ]
                        )
                    ]
                ]
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "Generated-events-retain-a-separate-link-to-their-authored-ancestor"
]

VerificationTest[
    With[{source = TypeTheoryToLean[$replayed["Environment"], $proofNames, "ProofStyle" -> "Tactics", "LeanEnvironment" -> $proofLean]},
        StringQ[source] && StringStartsQ[$proofText, source] && StringContainsQ[source, "theorem usesEarlier"] && StringContainsQ[source, "simp (disch := assumption)"] && StringFreeQ[source, "sorry"]
    ]
    ,
    True
    ,
    TestID -> "Re-export-restores-the-authored-scripts-and-rechecks-statements-and-assumptions"
]

LeanFreeEnvironment[$proofLean]

EndTestSection[]
