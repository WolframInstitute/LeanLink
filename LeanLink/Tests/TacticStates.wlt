BeginTestSection["TacticStates"]

Needs["WolframInstitute`TypeTheory`"]

$stateExample = LeanImportString["import Lean
open Lean Elab Tactic
namespace Interactive
macro \"next_step\" : tactic => `(tactic| simp)
elab \"bad_step\" : tactic => do (← getMainGoal).assign (mkConst ``True.intro)
elab \"drop_step\" : tactic => replaceMainGoal []
theorem add (n : Nat) : 0 + n = n := by simp
theorem commute (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩
theorem natDecision : 2 + 2 = 4 := by rfl
theorem trivialGoal : True := by trivial
theorem assumptionBySorry : 0 = 1 := by sorry
theorem unproved : 0 = 1 := assumptionBySorry
theorem witness (n : Nat) : ∃ k : Nat, k = n := by exact ⟨n, rfl⟩
theorem refl {α : Type u} (a : α) : a = a := rfl
end Interactive
"]

VerificationTest[
    $stateStart = LeanState[$stateExample, "Interactive.add"];
    $stateOpen = LeanTactic["intro n"][$stateStart];
    $stateDone = LeanTactic["next_step"][$stateOpen];
    $stateStart["Tactics"] === {}
    && First[$stateStart["Goals"]]["Case"] === None
    && $stateOpen["GoalCount"] === 1
    && $stateDone["Complete"]
    && $stateDone["Axioms"] === {"propext"}
    && $stateDone["Tactics"] === {LeanTactic["intro n"], LeanTactic["next_step"]}
    ,
    True
    ,
    TestID -> "LeanState-saves-successful-commands-including-an-imported-macro"
]

VerificationTest[
    Block[{cases = LeanTactic["induction n"][$stateOpen], after, closed},
        after = LeanTactic["case succ k ih => exact congrArg Nat.succ ih"][cases];
        closed = LeanTactic["rfl"][after];
        (#["Case"]& /@ cases["Goals"]) === {"zero", "succ"}
        && after["GoalCount"] === 1
        && closed["Complete"]
        && closed["Axioms"] === {}
        && $stateOpen["Tactics"] === {LeanTactic["intro n"]}
        && $stateDone["Tactics"] === {LeanTactic["intro n"], LeanTactic["next_step"]}
    ]
    ,
    True
    ,
    TestID -> "Successor-first-keeps-both-labels-and-earlier-states-usable"
]

VerificationTest[
    AllTrue[
        {
            {"commute", {"rintro p q ⟨hp,hq⟩", "constructor", "case right => exact hp", "assumption"}},
            {"witness", {"intro n", "refine ⟨?_, ?_⟩", "exact n", "rfl"}},
            {"trivialGoal", {"run_tac Lean.Elab.Tactic.evalTactic (← `(tactic|exact True.intro))"}},
            {"refl", {"intro a b", "first | skip; fail | rfl"}}
        }
        ,
        Function[pair,
            With[{result = LeanTactic[Last[pair]][LeanState[$stateExample, "Interactive." <> First[pair]]]},
                TrueQ[result["Complete"]] && result["Axioms"] === {} && result["Tactics"] === (LeanTactic /@ Last[pair])
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "LeanState-dependent-goals-case-selection-realizations-and-universe-parameters"
]

VerificationTest[
    With[{result = LeanTactic["native_decide"][LeanState[$stateExample, "Interactive.natDecision"]]},
        TrueQ[result["Complete"]] && MatchQ[result["Axioms"], {s_String /; StringContainsQ[s, "._native.native_decide."]}]
    ]
    ,
    True
    ,
    TestID -> "The-kernel-check-reports-native-computation-assumptions"
]

VerificationTest[
    With[{goal = LeanState[$stateExample, "Interactive.unproved"]},
        AllTrue[{"bad_step", "drop_step", "exact Interactive.assumptionBySorry", "sorry", "admit", "exact True.intro"}, Quiet[LeanTactic[#][goal], LeanTactic::err] === $Failed&]
        && ! goal["Complete"]
        && goal["Tactics"] === {}
    ]
    ,
    True
    ,
    TestID -> "An-empty-stack-a-bad-assignment-and-indirect-admissions-do-not-complete-the-proof"
]

$stateGoal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], TypeTheoryEnvironment["Prelude"]]

VerificationTest[
    Block[{replayed, env, source},
        replayed = LeanTacticReplay[$stateGoal, LeanTactic[$stateDone["Tactics"]], "LeanEnvironment" -> $stateExample];
        env = replayed["Environment"];
        source = TypeTheoryToLean[env, replayed["Name"], "ProofStyle" -> "Tactics", "LeanEnvironment" -> $stateExample];
        replayed["Proof"]["Goals"] === {}
        && First[replayed["Proof"]]["Statement"] === First[$stateGoal]["Statement"]
        && ! KeyExistsQ[replayed["Proof"]["Environment"], replayed["Name"]]
        && env[replayed["Name"]]["Tactics"] === replayed["Tactics"]
        && source === replayed["LeanSource"]
        && StringContainsQ[source, "intro n\n  next_step"]
    ]
    ,
    True
    ,
    TestID -> "LeanState-tactics-replay-against-a-fresh-TypeTheory-goal-and-recompile"
]

VerificationTest[
    AllTrue[{LeanTactic[{}], LeanTactic[{42}], LeanTactic[""]}, MatchQ[LeanTacticReplay[$stateGoal, #], Failure["LeanTacticSyntax", _]]&],
    True,
    TestID -> "Malformed-structured-commands-fail-before-Lean-elaboration"
]

If[ MemberQ[$stateGoal["Properties"], "CoreGoals"],
    VerificationTest[
        Block[{proof, env, source},
            proof = LeanTactic[$stateDone["Tactics"]][$stateGoal, "LeanEnvironment" -> $stateExample];
            env = TypeTheoryEnvironment[proof["Environment"], {TypeTheoryTheorem[Replayed, proof]}];
            source = TypeTheoryToLean[env, Replayed, "ProofStyle" -> "Tactics", "LeanEnvironment" -> $stateExample];
            proof["CoreGoals"] === {}
            && First[proof]["Statement"] === First[$stateGoal]["Statement"]
            && env[Replayed]["Tactics"] === proof["Tactics"]
            && StringQ[source]
            && StringContainsQ[source, "intro n\n  next_step"]
        ]
        ,
        True
        ,
        TestID -> "The-same-LeanState-commands-also-work-one-at-a-time-in-TypeTheory"
    ]
]

VerificationTest[
    Block[{bare = LeanImportString["theorem PlainGoal (p : Prop) (h : p) : p := h", "LoadExtensions" -> False]},
        WithCleanup[
            With[{state = LeanTactic[{"intro p h", "exact h"}][LeanState[bare, "PlainGoal"]]},
                TrueQ[state["Complete"]] && state["Axioms"] === {} && state["Tactics"] === {LeanTactic["intro p h"], LeanTactic["exact h"]}
            ]
            ,
            LeanFreeEnvironment[bare]
        ]
    ]
    ,
    True
    ,
    TestID -> "Imports-without-extensions-keep-basic-steps-without-loading-a-parser"
]

VerificationTest[
    Block[{initial = LeanState[$stateExample, "Interactive.commute"], closed},
        closed = LeanTactic[{LeanTactic["intro", {"p", "q", "h"}], LeanTactic[{"constructor", "exact h.2", "exact h.1"}]}][initial];
        closed["Complete"]
        && closed["Tactics"] === (LeanTactic /@ {"intro p q h", "constructor", "exact h.2", "exact h.1"})
        && Quiet[AllTrue[{LeanTactic[{42}], LeanTactic["unknown", 42], LeanTactic[{"intro p", 42, "sorry"}]}, #[initial] === $Failed&], LeanTactic::err]
    ]
    ,
    True
    ,
    TestID -> "LeanState-normalizes-structured-commands-and-rejects-malformed-actions"
]

VerificationTest[
    LeanFreeEnvironment[$stateExample];
    Quiet[LeanTactic["rfl"][$stateOpen], LeanTactic::err] === $Failed
    ,
    True
    ,
    TestID -> "Releasing-an-environment-releases-its-open-proof-states"
]

Clear[$stateExample, $stateStart, $stateOpen, $stateDone, $stateGoal]

EndTestSection[]
