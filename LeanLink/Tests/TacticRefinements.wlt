BeginTestSection["TacticRefinements"]

Needs["WolframInstitute`TypeTheory`"]

Get[FileNameJoin[{Wolfram`LeanLink`Private`$PacletRoot, "Tests", "Fixtures", "TacticProof.wl"}]]

If[ MemberQ[TypeTheoryProof[1 == 1]["Properties"], "CoreGoals"],
    VerificationTest[
        $refined = LeanTacticReplay[$proofLean, $proofNames, Method -> "Refine"];
        AssociationQ[$refined] && AllTrue[
            $proofNames
            ,
            Function[name,
                With[{r = $refined["Proofs"][name]},
                    r["Method"] === "Refine"
                    && r["Proof"]["CoreGoals"] === {}
                    && ! KeyExistsQ[r["Proof"]["Environment"], name]
                    && r["Tactics"] === $refined["Environment"][name]["Tactics"]
                    && FreeQ[r["Axioms"], "sorryAx"]
                    && AllTrue[r["Steps"], Function[link, MatchQ[r["Tactics"][[link["TacticIndex"]]], TypeTheoryTactic["Refine", _, _, "Origin" -> _String]]]]
                ]
            ]
        ]
        ,
        True
        ,
        TestID -> "Refine-replays-each-assignment-with-its-source-and-no-preloaded-target"
    ];
    VerificationTest[
        Block[{entry = $refined["Proofs"]["laterGoal"], data, script, start, states, mutant, missing, cyclic, order},
            data = First[entry["Proof"]];
            script = entry["Tactics"];
            start = WolframInstitute`TypeTheory`PackageScope`newProofState[data["Environment"], data["Statement"], data["UniverseParameters"]];
            states = FoldList[#2[#1]&, start, script];
            order = First[entry["Trace"]["steps"]]["children"];
            (* Use the actual recorded assignments. Keep the theorem itself
               unchanged and require each damaged proof to fail on its own. *)
            mutant = ReplacePart[script[[4]], 2 -> WolframInstitute`TypeTheory`PackageScope`naturalLiteral[0]][states[[4]]];
            missing = ReplacePart[script[[2]], 3 -> Most[script[[2, 3]]]];
            cyclic = ReplacePart[script[[2]], {3, 2, Key["Type"]} -> WolframInstitute`TypeTheory`PackageScope`metavariable[1]];
            {
                Lookup[states[[3]]["CoreGoals"], "Id"] === order,
                Lookup[states[[4]]["CoreGoals"], "Id"] === Reverse[order],
                Last[states]["CoreGoals"],
                MatchQ[mutant, _TypeTheoryProof],
                First[script[[5]][mutant]],
                First[missing[states[[2]]]],
                First[cyclic[states[[2]]]]
            }
        ]
        ,
        {True, True, {}, True, "TypeMismatch", "RefinementHole", "RefinementCyclic"}
        ,
        TestID -> "A-different-witness-does-not-close-the-equality-and-bad-dependencies-are-rejected"
    ];
    VerificationTest[
        With[{source = TypeTheoryToLean[$refined["Environment"], $proofNames, "ProofStyle" -> "Tactics", "LeanEnvironment" -> $proofLean]},
            StringQ[source] && StringStartsQ[$proofText, source] && StringContainsQ[source, "theorem usesEarlier"] && StringFreeQ[source, "sorry"]
        ]
        ,
        True
        ,
        TestID -> "Refine-exports-to-the-original-Lean-proof-with-statement-and-axiom-checks"
    ]
    ,
    VerificationTest[
        MatchQ[LeanTacticReplay[$proofLean, "plugin", Method -> "Refine"], Failure["RefineUnavailable", _]],
        True,
        TestID -> "Earlier-TypeTheory-versions-report-a-missing-Refine-explicitly"
    ]
]

LeanFreeEnvironment[$proofLean]

EndTestSection[]
