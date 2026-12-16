BeginTestSection["TacticStep"]

Needs["WolframInstitute`TypeTheory`"]

$stepPrelude = TypeTheoryEnvironment["Prelude"]

$stepNat = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], $stepPrelude]

$stepSwap = TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Implies[And[p, q], And[q, p]]], $stepPrelude]

If[ MemberQ[$stepNat["Properties"], "CoreGoals"],
    VerificationTest[
        Block[{lean = LeanImportString["import Init\ndef rawSeed : True := True.intro\n"], seed, open, closed, env, source},
            WithCleanup[
                seed = LeanToTypeTheory[lean, "True"];
                open = TypeTheoryProof["True", seed];
                Internal`InheritedBlock[
                    {Wolfram`LeanLink`Private`typeTheoryLibraryNames}
                    ,
                    Wolfram`LeanLink`Private`typeTheoryLibraryNames[] := Throw[False, "AllLibraries"];
                    Catch[
                        closed = LeanTactic["exact True.intro"][open, "LeanEnvironment" -> lean];
                        If[! MatchQ[closed, TypeTheoryProof[_Association]], Throw[False, "AllLibraries"]];
                        env = TypeTheoryEnvironment[closed["Environment"], {TypeTheoryTheorem["RawGoal", closed]}];
                        source = TypeTheoryToLean[env, "RawGoal", "ProofStyle" -> "Tactics", "LeanEnvironment" -> lean];
                        closed["CoreGoals"] === {} && StringQ[source] && StringContainsQ[source, "exact True.intro"]
                        ,
                        "AllLibraries"
                    ]
                ]
                ,
                LeanFreeEnvironment[lean]
            ]
        ]
        ,
        True
        ,
        TestID -> "Interactive-export-on-imported-constants-does-not-build-unrelated-TypeTheory-libraries"
    ];
    VerificationTest[
        Block[{seed, goal},
            seed = TypeTheoryEnvironment[TypeTheoryEnvironment[], {TypeTheoryAxiom["True", TypeUniverse[0]], TypeTheoryAxiom["True.intro", "True"]}];
            goal = TypeTheoryProof["True", seed];
            MatchQ[LeanTactic["exact True.intro"][goal], Failure["TacticDependencyMismatch", _]]
        ]
        ,
        True
        ,
        TestID -> "Axioms-with-the-names-of-Lean-inductives-cannot-supply-step-dependencies"
    ];
    VerificationTest[
        Block[{lean = LeanImportString["import Init\ndef warmProof : True := True.intro\n"], valid, other, solved, rejected},
            WithCleanup[
                valid = TypeTheoryProof["True", LeanToTypeTheory[lean, "True"]];
                other = TypeTheoryProof["True", TypeTheoryEnvironment[TypeTheoryEnvironment[], {TypeTheoryAxiom["True", TypeUniverse[0]], TypeTheoryAxiom["True.intro", "True"]}]];
                solved = LeanTactic["exact True.intro"][valid, "LeanEnvironment" -> lean];
                rejected = LeanTactic["exact True.intro"][other, "LeanEnvironment" -> lean];
                MatchQ[solved, TypeTheoryProof[_Association]] && solved["CoreGoals"] === {} && MatchQ[rejected, Failure["TacticDependencyMismatch", _]]
                ,
                LeanFreeEnvironment[lean]
            ]
        ]
        ,
        True
        ,
        TestID -> "A-warm-Lean-reference-still-checks-each-goals-own-dependencies"
    ];
    VerificationTest[
        $stepOpen = LeanTactic["intro n"][$stepNat];
        $stepProof = LeanTactic["simp"][$stepOpen];
        $stepEnv = TypeTheoryEnvironment[$stepProof["Environment"], {TypeTheoryTheorem[InteractiveNat, $stepProof]}];
        With[{source = TypeTheoryToLean[$stepEnv, InteractiveNat, "ProofStyle" -> "Tactics"]},
            Length[$stepOpen["CoreGoals"]] === 1
            && $stepProof["CoreGoals"] === {}
            && $stepProof["Tactics"] === $stepEnv[InteractiveNat]["Tactics"]
            && First[$stepProof]["Statement"] === First[$stepNat]["Statement"]
            && StringQ[source]
            && StringContainsQ[source, "intro n\n  simp"]
            && StringFreeQ[source, {"sorry", "TypeTheory.Association"}]
        ]
        ,
        True
        ,
        TestID -> "Lean-introduction-and-simp-run-on-a-TypeTheory-proof-and-round-trip"
    ];
    VerificationTest[
        Block[{Wolfram`LeanLink`Private`$issuedSteps = <||>, source},
            source = TypeTheoryToLean[$stepEnv, InteractiveNat, "ProofStyle" -> "Tactics"];
            StringQ[source] && StringContainsQ[source, "TypeTheory step"] && StringFreeQ[source, {"sorry", "\n  simp"}]
        ]
        ,
        True
        ,
        TestID -> "Without-the-live-action-check-the-recorded-refinements-without-running-origin-text"
    ];
    VerificationTest[
        $stepIntroduced = LeanTactic["rintro p q ⟨hp,hq⟩"][$stepSwap];
        $stepSplit = LeanTactic["constructor"][$stepIntroduced];
        With[{after = LeanTactic["case right => exact hp"][$stepSplit]},
            Lookup[$stepSplit["CoreGoals"], "Case"] === {HoldComplete["left"], HoldComplete["right"]}
            && Lookup[after["CoreGoals"], "Case"] === {HoldComplete["left"]}
            && TypeTheoryTactic["Assumption"][after]["CoreGoals"] === {}
            && LeanTactic["all_goals assumption"][$stepSplit]["CoreGoals"] === {}
        ]
        ,
        True
        ,
        TestID -> "Unicode-patterns-tagged-cases-and-all-goals-preserve-typed-siblings"
    ];
    VerificationTest[
        With[{started = TypeTheoryTactic["Introduce", n][$stepNat]},
            With[{cases = LeanTactic["induction n"][started]},
                Lookup[cases["CoreGoals"], "Case"] === {HoldComplete["zero"], HoldComplete["succ"]}
                && LeanTactic["rename_i k ih; exact congrArg Nat.succ ih"][TypeTheoryTactic["Reflexivity"][cases]]["CoreGoals"] === {}
            ]
        ]
        ,
        True
        ,
        TestID -> "Lean-induction-and-TypeTheory-reflexivity-retain-the-inaccessible-successor-binders"
    ];
    VerificationTest[
        Block[{proof = TypeTheoryTactic["Constructor"][$stepIntroduced], reordered, solved},
            reordered = LeanTactic["rotate_left"][proof];
            solved = LeanTactic[{"exact hp", "assumption"}][reordered];
            Lookup[proof["CoreGoals"], "Id"] === {None, None} && solved["CoreGoals"] === {} && MemberQ[solved["Tactics"], TypeTheoryTactic["Focus", 2, ___]]
        ]
        ,
        True
        ,
        TestID -> "Lean-rotation-can-select-an-unlabelled-TypeTheory-sibling"
    ];
    VerificationTest[
        Block[{goal = TypeTheoryProof[Exists[{Typed[x, NonNegativeIntegers]}, x == 2], $stepPrelude], pending, witness, wrong, natural},
            pending = LeanTactic["apply Exists.intro"][goal];
            witness = LeanTactic["rotate_left"][pending];
            wrong = LeanTactic["case w => exact 0"][pending];
            natural = TypeTheoryTactic["Constructor"][goal];
            MatchQ[Lookup[pending["CoreGoals"], "Id"], {_String, _String}]
            && Lookup[witness["CoreGoals"], "Id"] === Reverse[Lookup[pending["CoreGoals"], "Id"]]
            && Length[wrong["CoreGoals"]] === 1
            && FailureQ[LeanTactic["rfl"][wrong]]
            && LeanTactic["rfl"][pending]["CoreGoals"] === {}
            && LeanTactic[{"exact 2", "rfl"}][witness]["CoreGoals"] === {}
            && LeanTactic["rfl"][natural]["CoreGoals"] === {}
        ]
        ,
        True
        ,
        TestID -> "Open-witness-holes-use-their-identities-even-when-Focus-renumbers-them"
    ];
    VerificationTest[
        Block[{goal, pending, selected, solved, env, source},
            goal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Exists[{Typed[x, NonNegativeIntegers]}, x == n]], $stepPrelude];
            pending = LeanTactic[{"intro n", "apply Exists.intro"}][goal];
            selected = LeanTactic["case w => exact n"][pending];
            solved = TypeTheoryTactic["Reflexivity"][selected];
            env = TypeTheoryEnvironment[solved["Environment"], {TypeTheoryTheorem[LocalWitness, solved]}];
            source = TypeTheoryToLean[env, LocalWitness, "ProofStyle" -> "Tactics"];
            Length[pending["CoreGoals"]] === 2
            && Length[selected["CoreGoals"]] === 1
            && solved["CoreGoals"] === {}
            && First[solved]["Statement"] === First[goal]["Statement"]
            && env[LocalWitness]["Tactics"] === solved["Tactics"]
            && StringQ[source]
            && StringFreeQ[source, "sorry"]
        ]
        ,
        True
        ,
        TestID -> "A-shared-local-argument-survives-focus-and-dependent-substitution"
    ];
    VerificationTest[
        Block[{goal, witness, cases, premise, wrong, complete},
            goal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Exists[{Typed[f, TypeSpecifier[{NonNegativeIntegers} -> NonNegativeIntegers]]}, f[n] == n + 1]], $stepPrelude];
            witness = LeanTactic[{"intro n", "refine ⟨fun x => ?_, ?_⟩"}][goal];
            cases = {LeanTactic["apply Nat.succ"][witness], TypeTheoryTactic["Apply", "successor"][witness]};
            AllTrue[
                cases
                ,
                Function[partial,
                    premise = LeanTactic["exact x"][partial];
                    wrong = LeanTactic["exact (x + 1)"][partial];
                    complete = LeanTactic["rfl"][premise];
                    Length[partial["CoreGoals"]] === 2
                    && Length[premise["CoreGoals"]] === 1
                    && FailureQ[LeanTactic["rfl"][wrong]]
                    && complete["CoreGoals"] === {}
                    && First[complete]["Statement"] === First[goal]["Statement"]
                ]
            ]
        ]
        ,
        True
        ,
        TestID -> "Unfinished-function-witnesses-remain-opaque-until-the-body-is-complete"
    ];
    VerificationTest[
        Block[{goal, witness, after, env, source},
            goal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Exists[{Typed[f, TypeSpecifier[{NonNegativeIntegers} -> NonNegativeIntegers]]}, f[n] == n]], $stepPrelude];
            witness = LeanTactic[{"intro n", "refine ⟨fun x => ?_, ?_⟩", "have y : Nat := x"}][goal];
            after = LeanTactic[{"exact y", "rfl"}][witness];
            env = TypeTheoryEnvironment[after["Environment"], {TypeTheoryTheorem[IdentityWitness, after]}];
            source = TypeTheoryToLean[env, IdentityWitness, "ProofStyle" -> "Tactics"];
            after["CoreGoals"] === {} && after["Tactics"] === env[IdentityWitness]["Tactics"] && StringQ[source] && StringContainsQ[source, "have y : Nat := x"] && StringFreeQ[source, "sorry"]
        ]
        ,
        True
        ,
        TestID -> "A-local-definition-inside-a-lifted-existential-witness-round-trips"
    ];
    VerificationTest[
        With[{renamed = LeanTactic[{"intro p q h", "cases h", "rename_i hp hq"}][$stepSwap]},
            LeanTactic["exact ⟨hq,hp⟩"][renamed]["CoreGoals"] === {} && LeanTactic[{"intro n", "induction n", "case succ n ih => exact congrArg Nat.succ ih", "rfl"}][$stepNat]["CoreGoals"] === {}
        ]
        ,
        True
        ,
        TestID -> "Rename-inaccessible-hypotheses-and-shadow-a-cleared-induction-variable"
    ];
    VerificationTest[
        Block[{solved = LeanTactic["omega"][$stepOpen], env, source},
            env = TypeTheoryEnvironment[solved["Environment"], {TypeTheoryTheorem[ArithmeticZero, solved]}];
            source = TypeTheoryToLean[env, ArithmeticZero, "ProofStyle" -> "Tactics"];
            solved["CoreGoals"] === {} && env[ArithmeticZero]["Tactics"] === solved["Tactics"] && StringQ[source] && StringContainsQ[source, "intro n\n  omega"] && StringFreeQ[source, "sorry"]
        ]
        ,
        True
        ,
        TestID -> "Omega-recognizes-zero-after-reopening-an-interactive-goal"
    ];
    VerificationTest[
        Block[{solved, env, source},
            solved = LeanTactic[{TypeTheoryTactic["Introduce", n], LeanTactic["induction n"], TypeTheoryTactic["Reflexivity"], "rename_i k ih; exact congrArg Nat.succ ih"}][$stepNat];
            env = TypeTheoryEnvironment[solved["Environment"], {TypeTheoryTheorem[MixedInduction, solved]}];
            source = TypeTheoryToLean[env, MixedInduction, "ProofStyle" -> "Tactics"];
            solved["CoreGoals"] === {}
            && env[MixedInduction]["Tactics"] === solved["Tactics"]
            && StringQ[source]
            && StringContainsQ[source, "intro n\n  induction n\n  rfl\n  rename_i k ih; exact congrArg Nat.succ ih"]
        ]
        ,
        True
        ,
        TestID -> "Lean-and-TypeTheory-tactics-can-alternate-in-a-single-script"
    ];
    VerificationTest[
        MatchQ[LeanTactic[{"intro n", 1, "simp"}][$stepNat], Failure["LeanTacticSyntax", _]]
        && MatchQ[LeanTactic[{"intro n", "simp", "rfl", 1}][$stepNat], Failure["NoOpenGoal", _]]
        && LeanTactic[{LeanTactic[{"intro n", "simp"}]}][$stepNat]["CoreGoals"] === {}
        ,
        True
        ,
        TestID -> "Malformed-lists-and-earlier-failures-do-not-return-an-unevaluated-step"
    ];
    VerificationTest[
        With[{before = $stepOpen["CoreGoals"]},
            AllTrue[{"sorry", "admit", "exact (by sorry)", "this_tactic_is_unknown", "exact True.intro", "rfl"}, FailureQ[LeanTactic[#][$stepOpen]]&]
            && before === $stepOpen["CoreGoals"]
            && LeanTactic["simp"][$stepOpen]["CoreGoals"] === {}
            && MatchQ[LeanTactic["rfl"][$stepProof], Failure["NoOpenGoal", _]]
        ]
        ,
        True
        ,
        TestID -> "Rejected-tactics-do-not-update-the-goal-or-introduce-admissions"
    ];
    VerificationTest[
        Block[{lean = LeanImportString["theorem gap : ∀ n : Nat, 0 + n = n := by sorry\ntheorem hidden : ∀ n : Nat, 0 + n = n := by exact gap\nmacro \"finish_goal\" : tactic => `(tactic| simp)\n"]},
            WithCleanup[
                MatchQ[LeanTactic["exact hidden n"][$stepOpen, "LeanEnvironment" -> lean], Failure["LeanAdmission", _]] && LeanTactic["finish_goal"][$stepOpen, "LeanEnvironment" -> lean]["CoreGoals"] === {},
                LeanFreeEnvironment[lean]
            ]
        ]
        ,
        True
        ,
        TestID -> "A-tactic-extension-runs-in-the-given-environment-and-transitive-sorryAx-fails"
    ]
    ,
    VerificationTest[MatchQ[LeanTactic["intro n"][$stepNat], Failure["RefineUnavailable", _]], True, TestID -> "Older-TypeTheory-versions-require-the-complete-script-API"]
]

Clear[$stepPrelude, $stepNat, $stepSwap, $stepProof, $stepOpen, $stepEnv, $stepIntroduced, $stepSplit]

EndTestSection[]
