BeginTestSection["TacticStatements"]

Needs["WolframInstitute`TypeTheory`"]

$statementSource = Import[FileNameJoin[{Wolfram`LeanLink`Private`$PacletRoot, "Tests", "Fixtures", "TacticStatements.lean"}], "Text", CharacterEncoding -> "UTF-8"]

$statementLean = LeanImportString[$statementSource]

$statementNames = {"answer", "viaAnswer", "polyGoal", "literalGoal", "openGoal"}

VerificationTest[
    $statementOne = LeanToTypeTheory[$statementLean["answer"], "ProofStyle" -> "Goal"];
    $statementAll = LeanToTypeTheory[$statementLean, $statementNames, "ProofStyle" -> "Goal"];
    MatchQ[$statementOne, TypeTheoryProof[_Association]]
    && ! KeyExistsQ[$statementOne["Environment"], "proofOnly"]
    && Keys[$statementAll] === $statementNames
    && SameQ @@ (#["Environment"]& /@ Values[$statementAll])
    && First[$statementAll["polyGoal"]]["UniverseParameters"] === {HoldComplete["v"], HoldComplete["u"]}
    && AllTrue[Values[$statementAll], Length[#["Goals"]] === 1 && #["Tactics"] === {} && Intersection[Keys[#["Environment"]], Append[$statementNames, "proofOnly"]] === {}&]
    ,
    True
    ,
    TestID -> "Open-bare-statements-in-one-store-without-the-answers-or-their-private-premises"
]

VerificationTest[
    Block[{probe, solution},
        probe = "by\n  intro n\n  induction n with\n  | succ k ih => exact congrArg Nat.succ ih\n  | zero => rfl";
        solution = LeanTacticReplay[$statementOne, probe];
        AssociationQ[solution]
        && solution["Axioms"] === {}
        && solution["Proof"]["Goals"] === {}
        && Intersection[Keys[solution["Environment"]], {"answer", "proofOnly"}] === {}
        && StringContainsQ[solution["LeanSource"], probe]
        && TypeTheoryToLean[solution["Environment"], solution["Name"], "ProofStyle" -> "Tactics"] === solution["LeanSource"]
    ]
    ,
    True
    ,
    TestID -> "The-alternative-proof-by-induction-does-not-use-the-original-axiom"
]

VerificationTest[
    AllTrue[{"answer", "viaAnswer"}, Function[reference, MatchQ[LeanTacticReplay[$statementOne, "by exact " <> reference, "LeanEnvironment" -> $statementLean], Failure["TacticTargetPresent", _]]]],
    True,
    TestID -> "A-new-script-cannot-use-the-original-answer-even-through-another-theorem"
]

VerificationTest[
    AllTrue[
        {"polyGoal" -> "by intro B A a; rfl", "literalGoal" -> "by rfl", "openGoal" -> "by trivial"}
        ,
        Function[pair,
            With[{r = LeanTacticReplay[$statementAll[First[pair]], Last[pair]]},
                AssociationQ[r] && r["Proof"]["Goals"] === {} && Intersection[Keys[r["Environment"]], $statementNames] === {}
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "Polymorphic-literal-and-assumed-propositions-can-all-be-proved-independently"
]

VerificationTest[
    Block[{loaded = LeanToTypeTheory[$statementLean, "answer"]},
        MatchQ[LeanToTypeTheory[$statementLean, "answer", "ProofStyle" -> "Goal", "Environment" -> loaded], Failure["TacticTargetPresent", _]]
        && MatchQ[LeanToTypeTheory[$statementLean, "carrier", "ProofStyle" -> "Goal"], Failure["TheoremExpected", _]]
        && MatchQ[LeanToTypeTheory[$statementLean, "unknownType", "ProofStyle" -> "Goal"], Failure["TheoremExpected", _]]
        && MatchQ[LeanToTypeTheory[$statementLean, "noSuchTheorem", "ProofStyle" -> "Goal"], Failure["UnknownConstant", _]]
    ]
    ,
    True
    ,
    TestID -> "Reject-preloaded-answers-definitions-non-propositions-and-unknown-names"
]

If[ MemberQ[$statementOne["Properties"], "CoreGoals"],
    VerificationTest[
        Block[{opened = TypeTheoryTactic["Introduce", n][$statementOne], solved},
            solved = LeanTactic["simp"][opened];
            solved["CoreGoals"] === {} && ! KeyExistsQ[solved["Environment"], "answer"] && MatchQ[
                LeanTactic["exact viaAnswer n"][opened, "LeanEnvironment" -> $statementLean],
                Failure["TacticTargetPresent", _]
            ]
        ]
        ,
        True
        ,
        TestID -> "The-exclusion-survives-a-native-TypeTheory-step"
    ];
    VerificationTest[
        Block[{
            commands = <|
                "nestedLet" -> "intro n; extract_lets m; rfl",
                "liftedLet" -> "intro n; lift_lets; rfl",
                "lambdaLet" -> "intro n; funext m; extract_lets a; rfl",
                "overloaded" -> "intro n m h; omega"
            |>,
            goals
        },
            goals = LeanToTypeTheory[$statementLean, Keys[commands], "ProofStyle" -> "Goal"];
            AllTrue[
                Keys[commands]
                ,
                Function[name,
                    Block[{p, env, source},
                        p = LeanTactic[commands[name]][goals[name]];
                        If[! MatchQ[p, TypeTheoryProof[_Association]] || p["CoreGoals"] =!= {}, Return[False, Block]];
                        env = TypeTheoryEnvironment[p["Environment"], {TypeTheoryTheorem[Exercise, p]}];
                        source = TypeTheoryToLean[env, Exercise, "ProofStyle" -> "Tactics"];
                        StringQ[source] && StringContainsQ[source, commands[name]]
                    ]
                ]
            ]
        ]
        ,
        True
        ,
        TestID -> "Preserve-inner-lets-and-raw-literals-in-the-question-and-the-reissued-script"
    ]
]

LeanFreeEnvironment[$statementLean]

Clear[$statementSource, $statementLean, $statementNames, $statementOne, $statementAll]

EndTestSection[]
