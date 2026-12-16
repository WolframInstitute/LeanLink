BeginTestSection["ProofObjectReplay"]

Needs["WolframInstitute`TypeTheory`"]

VerificationTest[
    $transitiveObject = FindEquationalProof[a == c, {a == b, b == c}];
    $transitiveReplay = LeanTacticReplay[$transitiveObject];
    With[{links = $transitiveReplay["Links"]},
        {
            Keys[links]
            ,
            links["FinalGoal"]["Inputs"]
            ,
            $transitiveReplay["Proof"]["Goals"]
            ,
            $transitiveReplay["Axioms"]
            ,
            AllTrue[
                Keys[links]
                ,
                Function[name,
                    With[{proof = $transitiveReplay["Proofs"][name]},
                        ! KeyExistsQ[proof["Proof"]["Environment"], name]
                        && MatchQ[proof["KernelCheck"], _Success]
                        && proof["Annotation"]["LeanLink"]["ProofObject"] === links[name]
                        && $transitiveReplay["Environment"][name]["Tactics"] === proof["Tactics"]
                    ]
                ]
            ]
        }
    ]
    ,
    {{"SL1", "FinalGoal"}, {{"Hypothesis", 1}, {"SubstitutionLemma", 1}}, {}, {"U"}, True}
    ,
    TestID -> "Ground-premises-are-shared-and-each-derived-equation-has-a-checked-proof-and-links"
]

VerificationTest[
    Block[{file = FileNameJoin[{CreateDirectory[], "steps.tte"}], opened, script, source, original, trace},
        WithCleanup[
            Export[file, $transitiveReplay["Environment"]];
            opened = TypeTheoryEnvironment[File[file], "Check" -> True];
            script = opened["FinalGoal"]["Tactics"];
            original = Information[TypeTheoryTerm["FinalGoal", opened], "Annotation"]["LeanLink"]["InputProof"];
            trace = LeanTacticTrace[opened, "FinalGoal"];
            source = TypeTheoryToLean[opened, $transitiveObject];
            {
                TrueQ[Information[opened, "Provenance"]["Checked"]]
                ,
                script === $transitiveReplay["Tactics"]
                && trace["ActionNames"] === Cases[script, TypeTheoryTactic[name_String, ___] :> name]
                && trace["InputProof"] === original
                && trace["ProofObject"] === $transitiveReplay["Links"]["FinalGoal"]
                ,
                source === $transitiveReplay["Source"]
                ,
                original === With[{input = $transitiveObject},
                    HoldComplete[input]
                ]
                ,
                StringFreeQ[source, "sorry"]
            }
            ,
            DeleteDirectory[DirectoryName[file], DeleteContents -> True]
        ]
    ]
    ,
    {True, True, True, True, True}
    ,
    TestID -> "A-full-tte-retains-recorded-tactics-and-the-graph-rechecks-in-Lean"
]

VerificationTest[
    With[{changed = FindEquationalProof[g[x, y] == g[y, x], ForAll[{p, q}, g[p, q] == g[q, p]]]},
        FailureQ[TypeTheoryToLean[$transitiveReplay["Environment"], changed]]
    ]
    ,
    True
    ,
    TestID -> "Re-export-with-a-different-ProofObject-does-not-use-the-old-term"
]

VerificationTest[
    With[{proof = TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[c, Integers]}, (a + b) + c == b + (a + c)], "Integers"]["ProofObject"]},
        With[{replayed = LeanTacticReplay[proof]},
            AssociationQ[replayed]
            && FreeQ[replayed["Axioms"], "sorryAx"]
            && replayed["Proof"]["Goals"] === {}
            && Lookup[Values[replayed["Links"]], "Key"] === Select[Keys[Normal[proof["ProofDataset"]]], ! MemberQ[{"Axiom", "Hypothesis"}, First[#]]&]
            && TypeTheoryToLean[replayed["Environment"], proof] === replayed["Source"]
        ]
    ]
    ,
    True
    ,
    TestID -> "The-integer-exchange-equational-certificate-round-trips-through-both-kernels"
]

EndTestSection[]
