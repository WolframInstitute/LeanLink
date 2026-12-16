BeginTestSection["TacticBacktracking"]

Needs["WolframInstitute`TypeTheory`"]

$backtrackSource = Import[FileNameJoin[{Wolfram`LeanLink`Private`$PacletRoot, "Tests", "Fixtures", "TacticBacktracking.lean"}], "Text", CharacterEncoding -> "UTF-8"]

$backtrackLean = LeanImportString[$backtrackSource, "LoadExtensions" -> False]

$backtrackNames = {"generated", "supplied", "failedTry", "retryFirst", "failedRefl", "rollbackMixed", "solverChecks"}

VerificationTest[
    $retries = LeanTacticReplay[$backtrackLean, All];
    AssociationQ[$retries] && Keys[$retries["Proofs"]] === $backtrackNames && AllTrue[
        $backtrackNames
        ,
        Function[name,
            With[{p = $retries["Proofs"][name]},
                p["Proof"]["Goals"] === {}
                && ! KeyExistsQ[p["Proof"]["Environment"], name]
                && p["Tactics"] === $retries["Environment"][name]["Tactics"]
                && MatchQ[p["KernelCheck"], _Success]
                && FreeQ[p["Axioms"], "sorryAx"]
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "All-and-only-the-committed-tactic-proofs-pass-both-kernels"
]

VerificationTest[
    With[{p = $retries["Proofs"]["generated"]},
        MatchQ[p["Steps"], {KeyValuePattern[{"Source" -> "combine_test", "Expansion" -> {__Integer}}]}] && ContainsAll[Lookup[p["Trace"]["events"], "event"], First[p["Steps"]]["Expansion"]]
    ]
    ,
    True
    ,
    TestID -> "A-generated-macro-is-checked-at-its-source-boundary-and-retains-the-expansion-events"
]

VerificationTest[
    Block[{trace = $retries["Proofs"]["generated"]["Trace"], changed},
        changed = ReplacePart[trace, {Key["steps"], 1, Key["expansion"]} -> {First[trace["steps"]]["event"]}];
        trace =!= changed && MatchQ[LeanTacticReplay[$backtrackLean, "generated", "Trace" -> changed], Failure["TacticTraceMismatch", _]]
    ]
    ,
    True
    ,
    TestID -> "Replacing-only-the-generated-links-with-the-parent-event-invalidates-the-proof"
]

VerificationTest[
    With[{steps = $retries["Proofs"]["supplied"]["Steps"]},
        Count[Lookup[steps, "Source"], "exact h"] === 2 && DuplicateFreeQ[Lookup[steps, "Id"]]
    ]
    ,
    True
    ,
    TestID -> "A-tactic-supplied-as-a-macro-argument-is-checked-at-each-use"
]

VerificationTest[
    With[{actions = Function[name, Lookup[$retries["Proofs"][name]["Steps"], "Source"]] /@ $backtrackNames[[3 ;; 6]]},
        MemberQ[actions[[1]], "exact h"]
        && MemberQ[actions[[2]], "exact ⟨p, q⟩"]
        && MemberQ[actions[[3]], "simp"]
        && ContainsAll[actions[[4]], {"exact hp", "exact hq"}]
        && FreeQ[actions, "fail" | "exfalso" | "apply And.intro" | "apply False.elim"]
    ]
    ,
    True
    ,
    TestID -> "Rolled-back-try-and-first-alternatives-cannot-own-an-assignment"
]

VerificationTest[
    Block[{proof = $retries["Proofs"]["solverChecks"], ids, events},
        ids = proof["Steps"][[2]]["Expansion"];
        events = Select[proof["Trace"]["events"], MemberQ[ids, #["event"]]&];
        Lookup[proof["Steps"], "Source"] === {"constructor", "check_pair", "exact True.intro"}
        && DuplicateFreeQ[ids]
        && Length[events] === Length[ids]
        && Count[Lookup[events, "kind"], "Lean.Parser.Tactic.exact"] === 2
        && AllTrue[events, #["original"] === False&]
    ]
    ,
    True
    ,
    TestID -> "Private-solver-goals-retain-both-checks-and-leave-the-sibling-in-order"
]

VerificationTest[
    Block[{trace = $retries["Proofs"]["solverChecks"]["Trace"], changed},
        changed = Delete[trace, {Key["steps"], 2, Key["expansion"], 1}];
        trace =!= changed && MatchQ[LeanTacticReplay[$backtrackLean, "solverChecks", "Trace" -> changed], Failure["TacticTraceMismatch", _]]
    ]
    ,
    True
    ,
    TestID -> "Removing-an-internal-solver-check-invalidates-replay-with-the-theorem-intact"
]

VerificationTest[
    TypeTheoryToLean[$retries["Environment"], $backtrackNames, "ProofStyle" -> "Tactics", "LeanEnvironment" -> $backtrackLean] === $backtrackSource,
    True,
    TestID -> "Recompilation-retains-original-source-including-failed-alternatives"
]

LeanFreeEnvironment[$backtrackLean]

Clear[$backtrackSource, $backtrackLean, $backtrackNames, $retries]

EndTestSection[]
