BeginTestSection["TacticControls"]

Needs["WolframInstitute`TypeTheory`"]

$controlGoal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], TypeTheoryEnvironment["Prelude"]]

$controlSource = "theorem byCases (n : Nat) : 0 + n = n := by
  by_cases h : n = 0
  case neg => simp
  simp
"

$controlLean = LeanImportString[$controlSource]

VerificationTest[
    Block[{initial, split, remaining, closed, copied},
        initial = LeanState[$controlLean, "byCases"];
        split = LeanTactic[{"intro n", "by_cases h : n = 0"}][initial];
        remaining = LeanTactic["case neg => simp"][split];
        closed = LeanTactic["simp"][remaining];
        copied = LeanTacticReplay[$controlGoal, LeanTactic[closed["Tactics"]]];
        (#["Case"]& /@ split["Goals"]) === {"pos", "neg"}
        && (#["Case"]& /@ remaining["Goals"]) === {"pos"}
        && TrueQ[closed["Complete"]]
        && copied["Proof"]["Goals"] === {}
        && copied["Axioms"] === closed["Axioms"]
        && StringContainsQ[copied["LeanSource"], "case neg => simp"]
    ]
    ,
    True
    ,
    TestID -> "Macro-generated-branches-retain-the-names-used-by-case"
]

VerificationTest[
    Block[{r = LeanTacticReplay[$controlLean, "byCases"], tags},
        tags = Cases[Lookup[r["Steps"], "Case"], _String];
        r["Proof"]["Goals"] === {}
        && MemberQ[tags, "pos"]
        && AllTrue[tags, StringFreeQ["_hyg"]]
        && TypeTheoryToLean[r["Environment"], "byCases", "ProofStyle" -> "Tactics", "LeanEnvironment" -> $controlLean] === $controlSource
    ]
    ,
    True
    ,
    TestID -> "Stored-branch-labels-are-stable-through-module-recompilation"
]

If[ MemberQ[$controlGoal["Properties"], "CoreGoals"],
    VerificationTest[
        Block[{split, remaining, closed, env, source},
            split = LeanTactic[{"intro n", "by_cases h : n = 0"}][$controlGoal];
            remaining = LeanTactic["case neg => simp"][split];
            closed = LeanTactic["simp"][remaining];
            env = TypeTheoryEnvironment[closed["Environment"], {TypeTheoryTheorem[SplitProof, closed]}];
            source = TypeTheoryToLean[env, SplitProof, "ProofStyle" -> "Tactics"];
            Lookup[split["CoreGoals"], "Case"] === {HoldComplete["pos"], HoldComplete["neg"]}
            && DuplicateFreeQ[Lookup[split["CoreGoals"], "Id"]]
            && remaining["CoreGoals"] === Take[split["CoreGoals"], 1]
            && closed["CoreGoals"] === {}
            && env[SplitProof]["Tactics"] === closed["Tactics"]
            && StringQ[source]
            && StringContainsQ[source, "by_cases h : n = 0\n  case neg => simp\n  simp"]
            && FailureQ[LeanTactic["case neg => simp"][remaining]]
        ]
        ,
        True
        ,
        TestID -> "Selecting-a-generated-case-preserves-the-other-goal-and-refuses-a-stale-tag"
    ];
    VerificationTest[
        Block[{initial, started, moved, closed, env, source},
            initial = TypeTheoryProof[And[2 + 2 == 4, 3 + 3 == 6], TypeTheoryEnvironment["Prelude"]];
            started = LeanTactic["constructor"][initial];
            moved = LeanTactic[{"rotate_left", "skip", "rotate_right"}][started];
            closed = LeanTactic[{"try fail", "all_goals rfl"}][moved];
            env = TypeTheoryEnvironment[closed["Environment"], {TypeTheoryTheorem[Reordered, closed]}];
            source = TypeTheoryToLean[env, Reordered, "ProofStyle" -> "Tactics"];
            KeyDrop[moved["CoreGoals"], "Id"] === KeyDrop[started["CoreGoals"], "Id"]
            && closed["CoreGoals"] === {}
            && StringQ[source]
            && StringContainsQ[source, "rotate_left\n  skip\n  rotate_right\n  try fail\n  all_goals rfl"]
        ]
        ,
        True
        ,
        TestID -> "Reordering-and-successful-no-op-commands-remain-in-the-interactive-script"
    ]
]

VerificationTest[
    With[{ids = {"left", "mid", "right", "last"}},
        Wolfram`LeanLink`Private`stepFocusOrder[ids, RotateRight[ids]] === {"last"} && Wolfram`LeanLink`Private`stepFocusOrder[ids, ids] === {} && AllTrue[
            Permutations[ids]
            ,
            Function[permutation,
                With[{moves = Wolfram`LeanLink`Private`stepFocusOrder[ids, permutation]},
                    DuplicateFreeQ[moves] && Fold[Prepend[DeleteCases[#1, #2], #2]&, ids, moves] === permutation
                ]
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "All-four-goal-permutations-keep-the-longest-untouched-suffix"
]

If[ MatchQ[TypeTheoryTactic["Focus", 1, "Origin" -> "probe"][$controlGoal], TypeTheoryProof[_Association]],
    VerificationTest[
        Block[{start, initial, actions, trace, proof, commands, env, source},
            start = TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Implies[p, Implies[q, And[p, q]]]], TypeTheoryEnvironment["Prelude"]];
            initial = TypeTheoryTactic["Constructor"][TypeTheoryTactic["Introduce", p, q, hp, hq][start]];
            commands = {"skip", "guard_hyp hp : p", "rotate_left", "assumption", "assumption"};
            proof = FoldList[Function[{st, cmd}, LeanTactic[cmd][st]], initial, commands];
            trace = LeanTacticTrace[Last[proof]];
            actions = trace["ActionNames"];
            env = TypeTheoryEnvironment[Last[proof]["Environment"], {TypeTheoryTheorem[Permuted, Last[proof]]}];
            source = TypeTheoryToLean[env, Permuted, "ProofStyle" -> "Tactics"];
            Lookup[initial["CoreGoals"], "Id"] === {None, None}
            && FailureQ[LeanTactic["guard_hyp hp : q"][initial]]
            && SameQ @@ (#["CoreGoals"]& /@ Take[proof, 3])
            && proof[[4]]["CoreGoals"] === Reverse[initial["CoreGoals"]]
            && Last[proof]["CoreGoals"] === {}
            && actions === {"Introduce", "Constructor", "Focus", "Focus", "Focus", "Refine", "Refine"}
            && Lookup[trace["Commands"], "Source"] === commands
            && Length[trace["Steps"]] === 2
            && LeanTacticTrace[env, Permuted] === trace
            && StringQ[source]
            && StringContainsQ[source, StringRiffle[commands, "\n  "]]
        ]
        ,
        True
        ,
        TestID -> "Unlabelled-controls-retain-their-command-without-inventing-an-assignment"
    ];
    VerificationTest[
        Block[{start, proof, actions, commands, altered, trace, kept, env, file, reopened},
            start = TypeTheoryProof[Exists[{Typed[x, NonNegativeIntegers]}, x == 2], TypeTheoryEnvironment["Prelude"]];
            commands = {"apply Exists.intro", "skip", "rotate_left", "guard_target =ₛ Nat", "exact 2", "rfl"};
            proof = LeanTactic[commands][start];
            actions = proof["Tactics"];
            trace = LeanTacticTrace[proof];
            altered = ReplacePart[actions, 3 -> Replace[actions[[3]], TypeTheoryTactic["Focus", _String, opt_] :> TypeTheoryTactic["Focus", "other", opt]]];
            env = TypeTheoryEnvironment[proof["Environment"], {TypeTheoryTheorem["WitnessProof", proof]}];
            file = FileNameJoin[{$TemporaryDirectory, CreateUUID[] <> ".tte"}];
            kept = WithCleanup[
                Export[file, env];
                reopened = TypeTheoryEnvironment[File[file], "Check" -> True];
                TrueQ[Information[reopened, "Provenance"]["Checked"]] && reopened["WitnessProof"]["Tactics"] === actions && LeanTacticTrace[reopened, "WitnessProof"] === trace
                ,
                If[FileExistsQ[file], DeleteFile[file]]
            ];
            kept
            && proof["CoreGoals"] === {}
            && TypeTheoryAxiomClosure[proof] === <||>
            && trace["ActionNames"] === {"Refine", "Focus", "Focus", "Focus", "Refine", "Refine"}
            && Length[trace["Steps"]] === 3
            && Lookup[trace["Commands"], "Source"] === commands
            && With[{bad = altered},
                MatchQ[Wolfram`LeanLink`Private`proofTraceData[HoldComplete[bad]], Failure["TacticMetadata", _]]
            ]
        ]
        ,
        True
        ,
        TestID -> "Control-commands-with-dependent-goals-survive-checked-read-and-refuse-swapped-selectors"
    ]
]

LeanFreeEnvironment[$controlLean]

Clear[$controlGoal, $controlLean, $controlSource]

EndTestSection[]
