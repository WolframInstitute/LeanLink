BeginTestSection["TacticContexts"]

Needs["WolframInstitute`TypeTheory`"]

$contextPrelude = TypeTheoryEnvironment["Prelude"]

$contextNat = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], $contextPrelude]

If[ MemberQ[$contextNat["Properties"], "CoreGoals"],
    VerificationTest[
        Block[{lean, goal, solved, env, source, recovered},
            lean = LeanImportString["import Lean
elab \"check_outer\" t:term : tactic => do
  discard <| Lean.Elab.Term.elabType t
theorem prepared {X : Type} (x y : X) (h : x = y) : y = x := h.symm"];
            WithCleanup[
                goal = LeanToTypeTheory[lean, "prepared", "ProofStyle" -> "Goal"];
                solved = LeanTactic[{"intro X x y h", "check_outer X\nexact h.symm"}][goal, "LeanEnvironment" -> lean];
                env = TypeTheoryEnvironment[solved["Environment"], {TypeTheoryTheorem["ExplicitAnswer", solved]}];
                source = TypeTheoryToLean[env, "ExplicitAnswer", "ProofStyle" -> "Tactics", "LeanEnvironment" -> lean];
                recovered = Block[{Wolfram`LeanLink`Private`$issuedSteps = <||>},
                    TypeTheoryToLean[env, "ExplicitAnswer", "ProofStyle" -> "Tactics"]
                ];
                solved["CoreGoals"] === {}
                && TypeTheoryAxiomClosure[solved] === <||>
                && ! KeyExistsQ[env, "prepared"]
                && env["ExplicitAnswer"]["Tactics"] === solved["Tactics"]
                && StringQ[source]
                && StringContainsQ[source, "check_outer X"]
                && StringContainsQ[source, "exact h.symm"]
                && StringQ[recovered]
                && StringContainsQ[recovered, "TypeTheory step"]
                && StringFreeQ[recovered, "check_outer" | "h.symm" | "sorry"]
                ,
                LeanFreeEnvironment[lean]
            ]
        ]
        ,
        True
        ,
        TestID -> "Step-elaborators-see-introduced-locals-and-recovered-assignments-keep-implicit-arguments"
    ];
    VerificationTest[
        Block[{start, kept, cleared, proof, env, source},
            start = LeanTactic[{"intro n", "let x := n"}][$contextNat];
            kept = LeanTactic["have h : x = n := rfl"][start];
            cleared = LeanTactic["clear_value x"][kept];
            proof = LeanTactic["simp"][cleared];
            env = TypeTheoryEnvironment[proof["Environment"], {TypeTheoryTheorem[LocalLet, proof]}];
            source = TypeTheoryToLean[env, LocalLet, "ProofStyle" -> "Tactics"];
            KeyExistsQ[First[kept["CoreGoals"]]["Context"][[2]], "Value"]
            && ! KeyExistsQ[First[cleared["CoreGoals"]]["Context"][[2]], "Value"]
            && proof["CoreGoals"] === {}
            && env[LocalLet]["Tactics"] === proof["Tactics"]
            && StringQ[source]
            && StringContainsQ[source, "let x := n\n  have h : x = n := rfl\n  clear_value x"]
        ]
        ,
        True
        ,
        TestID -> "Interactive-let-remains-visible-to-a-later-have-and-clear-value"
    ];
    VerificationTest[
        Block[{start, checked, proof, env, source},
            start = LeanTactic[{"intro n", "let a := n", "let a := a + 1"}][$contextNat];
            checked = LeanTactic["have h : a = n + 1 := rfl"][start];
            proof = LeanTactic["exact Nat.zero_add n"][checked];
            env = TypeTheoryEnvironment[proof["Environment"], {TypeTheoryTheorem[ShadowedLet, proof]}];
            source = TypeTheoryToLean[env, ShadowedLet, "ProofStyle" -> "Tactics"];
            FailureQ[LeanTactic["have h : a = n := rfl"][start]] && proof["CoreGoals"] === {} && env[ShadowedLet]["Tactics"] === proof["Tactics"] && StringQ[source] && StringCount[source, "let a :="] === 2
        ]
        ,
        True
        ,
        TestID -> "Two-shadowed-lets-have-distinct-positions-and-types"
    ];
    VerificationTest[
        Block[{goal, witness, left, right, env},
            goal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Exists[{Typed[w, NonNegativeIntegers]}, w == n]], $contextPrelude];
            witness = LeanTactic[{"intro n", "let k := n", "refine ⟨?_, ?_⟩"}][goal];
            left = LeanTactic[{"exact k", "rfl"}][witness];
            right = LeanTactic[{"rotate_left", "rfl"}][witness];
            env = TypeTheoryEnvironment[left["Environment"], {TypeTheoryTheorem[DirectLetWitness, left], TypeTheoryTheorem[InferredLetWitness, right]}];
            Length[witness["CoreGoals"]] === 2
            && left["CoreGoals"] === {}
            && right["CoreGoals"] === {}
            && First[left]["Statement"] === First[goal]["Statement"]
            && First[right]["Statement"] === First[goal]["Statement"]
            && KeyExistsQ[env, DirectLetWitness]
            && KeyExistsQ[env, InferredLetWitness]
        ]
        ,
        True
        ,
        TestID -> "Dependent-witness-in-a-let-context-can-be-given-or-inferred-under-focus"
    ];
    VerificationTest[
        Block[{source, lean, goal, proof, env, text, command},
            source = "import Lean
open Lean Elab Tactic
elab \"false_decision\" : tactic => withMainContext do
  let name ← mkAuxDeclName `_native.native_decide.ax
  addDecl (.axiomDecl {name, type := mkConst ``False, levelParams := [], isUnsafe := false})
  (← getMainGoal).assign (mkConst name)
";
            lean = LeanImportString[source];
            WithCleanup[
                goal = TypeTheoryProof[True, $contextPrelude];
                command = "run_tac Lean.Elab.Tactic.evalTactic (← `(tactic|exact True.intro))";
                proof = LeanTactic[command][goal, "LeanEnvironment" -> lean];
                env = TypeTheoryEnvironment[proof["Environment"], {TypeTheoryTheorem[Realization, proof]}];
                text = TypeTheoryToLean[env, Realization, "ProofStyle" -> "Tactics", "LeanEnvironment" -> lean];
                proof["CoreGoals"] === {} && TypeTheoryAxiomClosure[proof] === <||> && StringQ[text] && StringContainsQ[text, command] && MatchQ[
                    LeanTactic["false_decision"][TypeTheoryProof[False, $contextPrelude], "LeanEnvironment" -> lean],
                    Failure["LeanTacticFailed", KeyValuePattern["MessageParameters" -> {s_String /; StringContainsQ[s, "opaque auxiliary declaration"]}]]
                ]
                ,
                LeanFreeEnvironment[lean]
            ]
        ]
        ,
        True
        ,
        TestID -> "Imported-realizations-work-and-a-native-looking-name-cannot-introduce-False"
    ];
    VerificationTest[
        Block[{goal, split, left, proof, env, source, recovered, changed},
            goal = TypeTheoryProof[And[2 + 2 == 4, 3 + 3 == 6], $contextPrelude];
            split = LeanTactic["constructor"][goal];
            left = LeanTactic["native_decide"][split];
            proof = LeanTactic["native_decide"][left];
            env = TypeTheoryEnvironment[proof["Environment"], {TypeTheoryTheorem[TwoComputations, proof]}];
            source = TypeTheoryToLean[env, TwoComputations, "ProofStyle" -> "Tactics"];
            recovered = Block[{Wolfram`LeanLink`Private`$issuedSteps = <||>},
                TypeTheoryToLean[env, TwoComputations, "ProofStyle" -> "Tactics"]
            ];
            (* Replacing both commands by rfl still proves the same statement.
               It must fail the separate check on the computation assumptions. *)
            changed = Block[{Wolfram`LeanLink`Private`$issuedSteps = Wolfram`LeanLink`Private`$issuedSteps /. "native_decide" -> "rfl"},
                TypeTheoryToLean[env, TwoComputations, "ProofStyle" -> "Tactics"]
            ];
            With[{axioms = Keys[TypeTheoryAxiomClosure[proof]]},
                Length[left["CoreGoals"]] === 1
                && proof["CoreGoals"] === {}
                && Length[axioms] === 2
                && AllTrue[axioms, StringContainsQ["._native.native_decide.ax_"]]
                && env[TwoComputations]["Tactics"] === proof["Tactics"]
                && StringQ[source]
                && StringCount[source, "native_decide"] === 2
                && StringFreeQ[source, "sorry"]
                && StringQ[recovered]
                && StringCount[recovered, "native_decide"] === 2
                && StringFreeQ[recovered, "axiom " | "._native." | "sorry"]
                && MatchQ[changed, Failure["TacticDecisionChanged", _]]
                && FailureQ[LeanTactic["native_decide"][TypeTheoryProof[2 + 2 == 5, $contextPrelude]]]
            ]
        ]
        ,
        True
        ,
        TestID -> "Independent-native-decisions-retain-distinct-computation-assumptions"
    ]
    ,
    VerificationTest[FailureQ[LeanTactic["native_decide"][$contextNat]], True, TestID -> "Unextended-TypeTheory-keeps-complete-script-decision-support-separate"]
]

Clear[$contextPrelude, $contextNat]

EndTestSection[]
