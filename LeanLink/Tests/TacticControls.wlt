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

LeanFreeEnvironment[$controlLean]

Clear[$controlGoal, $controlLean, $controlSource]

EndTestSection[]
