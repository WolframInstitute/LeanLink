BeginTestSection["TacticTransfer"]

Needs["WolframInstitute`TypeTheory`"]

$transferLean = LeanImportString["import Lean
open Lean Elab Tactic
namespace Live
axiom proofOnly : ∀ n : Nat, 0 + n = n
theorem answer (n : Nat) : 0 + n = n := proofOnly n
theorem shortcut (n : Nat) : 0 + n = n := answer n
theorem witness (n : Nat) : ∃ k : Nat, k = n := by exact ⟨n, rfl⟩
theorem successor (n : Nat) : ∃ f : Nat → Nat, f n = Nat.succ n := ⟨Nat.succ, rfl⟩
theorem functions (n : Nat) : ∃ f g : Nat → Nat, f n = g n := ⟨id, id, rfl⟩
theorem swap (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩
theorem poly {α : Type u} (a : α) : a = a := rfl
theorem inhabited {α : Type u} (a : α) : Nonempty α := ⟨a⟩
theorem simple : True := by trivial
theorem arithmetic : (2 : Nat) + 2 = 4 := by rfl
theorem bits (x y : BitVec 8) : x ^^^ y ^^^ x = y := by bv_decide
macro \"close_zero\" : tactic => `(tactic| simp)
elab \"live_only\" : tactic => do
  unless (← getEnv).mainModule == `LeanLinkState do
    throwError \"This tactic only runs on a LeanState\"
  (← getMainGoal).assign (mkConst ``True.intro)
  replaceMainGoal []
end Live
"]

$transferStart = LeanState[$transferLean, "Live.answer"]

$transferOpen = LeanTactic["intro n"][$transferStart]

$transferMacro = LeanTactic["close_zero"][$transferOpen]

$transferSelf = LeanTactic["exact Live.shortcut n"][$transferOpen]

$transferQuestion = LeanToTypeTheory[$transferStart]

VerificationTest[
    $transferStart["Theorem"] === "Live.answer"
    && $transferOpen["Theorem"] === $transferStart["Theorem"]
    && MatchQ[$transferQuestion, TypeTheoryProof[_Association]]
    && Length[$transferQuestion["Goals"]] === 1
    && $transferQuestion["Tactics"] === {}
    && Intersection[Keys[$transferQuestion["Environment"]], {"Live.answer", "Live.proofOnly"}] === {}
    ,
    True
    ,
    TestID -> "Open-a-live-state-with-just-the-statement"
]

VerificationTest[
    Block[{checked = LeanTacticReplay[$transferMacro, "Name" -> "Replacement"], source},
        source = TypeTheoryToLean[checked["Environment"], checked["Name"], "ProofStyle" -> "Tactics", "LeanEnvironment" -> $transferLean];
        checked["Proof"]["Goals"] === {}
        && checked["Axioms"] === {"propext"}
        && Intersection[Keys[checked["Environment"]], {"Live.answer", "Live.shortcut", "Live.proofOnly"}] === {}
        && StringQ[source]
        && StringContainsQ[source, "intro n\n  close_zero"]
        && source === checked["LeanSource"]
    ]
    ,
    True
    ,
    TestID -> "A-completed-states-commands-recompile-with-the-original-macro-and-without-the-original-assumption"
]

VerificationTest[
    MatchQ[LeanTacticReplay[$transferOpen], Failure["ProofIncomplete", _]]
    && MatchQ[LeanTacticReplay[$transferSelf], Failure["TacticTargetPresent", _]]
    && MatchQ[LeanToTypeTheory[$transferStart, "Environment" -> LeanToTypeTheory[$transferLean, "Live.answer"]], Failure["TacticTargetPresent", _]]
    ,
    True
    ,
    TestID -> "A-complete-script-must-close-and-can-never-import-the-answer"
]

VerificationTest[
    AllTrue[
        {"Tactics" -> {LeanTactic["sorry"]}, "goals" -> $transferOpen["Goals"], "Theorem" -> "Live.simple", "Axioms" -> {}}
        ,
        Function[change,
            With[{edited = Construct[LeanState, Append[First[$transferMacro], change]]},
                MatchQ[LeanToTypeTheory[edited], Failure["LeanStateMismatch", _]] && MatchQ[LeanTacticReplay[edited], Failure["LeanStateMismatch", _]]
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "Refuse-edits-to-the-native-state-before-replaying-anything"
]

If[ MemberQ[$transferQuestion["Properties"], "CoreGoals"],
    VerificationTest[
        Block[{start, prefix, last, native, state, open, first, second, whole, env, source},
            start = LeanState[$transferLean, "Live.inhabited"];
            prefix = {"intro α a", "let rec pick : Nat → α\n  | 0 => a\n  | n+1 => pick n"};
            last = "exact ⟨pick 3⟩";
            native = LeanTactic[prefix][start];
            state = LeanTactic[last][native];
            open = LeanToTypeTheory[native];
            first = LeanTactic[last][open, "LeanEnvironment" -> $transferLean];
            second = LeanToTypeTheory[state];
            whole = LeanTactic[StringRiffle[Append[prefix, last], "\n"]][LeanToTypeTheory[start], "LeanEnvironment" -> $transferLean];
            env = TypeTheoryEnvironment[first["Environment"], {TypeTheoryTheorem["Picked", first]}];
            source = TypeTheoryToLean[env, "Picked", "ProofStyle" -> "Tactics", "LeanEnvironment" -> $transferLean];
            state["Complete"]
            && state["Axioms"] === {}
            && Length[First[open["CoreGoals"]]["Context"]] === 3
            && AllTrue[{first, second, whole}, #["CoreGoals"] === {} && TypeTheoryAxiomClosure[#] === <||>&]
            && ! KeyExistsQ[env, "Live.inhabited"]
            && env["Picked"]["Tactics"] === first["Tactics"]
            && StringQ[source]
            && StringContainsQ[source, "let rec pick"]
            && StringContainsQ[source, last]
        ]
        ,
        True
        ,
        TestID -> "Open-completed-and-single-step-proofs-share-the-same-local-recursive-function"
    ];
    VerificationTest[
        Internal`InheritedBlock[
            {Wolfram`LeanLink`Private`stepRequest, Wolfram`LeanLink`Private`captureTheorems, Wolfram`LeanLink`Private`compileGoal, Wolfram`LeanLink`Private`$applyTacticFn}
            ,
            Clear[Wolfram`LeanLink`Private`stepRequest, Wolfram`LeanLink`Private`captureTheorems, Wolfram`LeanLink`Private`compileGoal, Wolfram`LeanLink`Private`$applyTacticFn];
            Wolfram`LeanLink`Private`stepRequest[___] := Throw[False, "Elaboration"];
            Wolfram`LeanLink`Private`captureTheorems[___] := Throw[False, "Elaboration"];
            Wolfram`LeanLink`Private`compileGoal[___] := Throw[False, "Elaboration"];
            Wolfram`LeanLink`Private`$applyTacticFn := Throw[False, "Elaboration"];
            Catch[
                With[{proof = LeanToTypeTheory[$transferMacro]},
                    MatchQ[proof, TypeTheoryProof[_Association]]
                    && proof["CoreGoals"] === {}
                    && Count[proof["Tactics"], TypeTheoryTactic["Refine", ___]] === 2
                    && LeanTacticsToTypeTheory[$transferMacro] === proof["Tactics"]
                    && ! KeyExistsQ[proof["Environment"], "Live.proofOnly"]
                    && MatchQ[LeanToTypeTheory[$transferSelf], Failure["TacticTargetPresent", _]]
                ]
                ,
                "Elaboration"
            ]
        ]
        ,
        True
        ,
        TestID -> "Read-the-actual-assignments-on-the-chosen-branch-without-running-the-commands-again"
    ];
    VerificationTest[
        Block[{start = LeanState[$transferLean, "Live.simple"], native, again, proof, admitted, text},
            native = LeanTactic["live_only"][start];
            again = LeanTactic["live_only"][LeanToTypeTheory[start], "LeanEnvironment" -> $transferLean];
            proof = LeanToTypeTheory[native];
            admitted = TypeTheoryEnvironment[proof["Environment"], {TypeTheoryTheorem["Transferred", proof]}];
            text = TypeTheoryToLean[admitted, "Transferred", "ProofStyle" -> "Tactics"];
            native["Complete"] && FailureQ[again] && proof["Goals"] === {} && admitted["Transferred"]["Tactics"] === proof["Tactics"] && StringQ[text] && StringFreeQ[text, "live_only" | "sorry"]
        ]
        ,
        True
        ,
        TestID -> "An-elaborator-tied-to-the-original-session-transfers-without-being-called-in-a-new-context"
    ];
    VerificationTest[
        Block[{branches, mid, p, done, env, script},
            branches = LeanTactic["induction n"][$transferOpen];
            mid = LeanTactic["case succ k ih => exact congrArg Nat.succ ih"][branches];
            p = LeanToTypeTheory[mid];
            done = TypeTheoryTactic["Reflexivity"][p];
            env = TypeTheoryEnvironment[done["Environment"], {TypeTheoryTheorem["Continue", done]}];
            script = TypeTheoryToLean[env, "Continue", "ProofStyle" -> "Tactics", "LeanEnvironment" -> $transferLean];
            Lookup[LeanToTypeTheory[branches]["CoreGoals"], "Case"] === {HoldComplete["zero"], HoldComplete["succ"]}
            && Lookup[p["CoreGoals"], "Case"] === {HoldComplete["zero"]}
            && done["CoreGoals"] === {}
            && KeyExistsQ[env, "Continue"]
            && env["Continue"]["Tactics"] === done["Tactics"]
            && StringQ[script]
            && StringContainsQ[script, "case succ k ih"]
            && StringContainsQ[script, "rfl"]
        ]
        ,
        True
        ,
        TestID -> "Transfer-the-remaining-case-and-close-it-in-TypeTheory"
    ];
    VerificationTest[
        Block[{start, live, proof, wrong, closed, env, script, done},
            start = LeanState[$transferLean, "Live.successor"];
            live = LeanTactic[{"intro n", "refine ⟨fun x => ?_, ?_⟩", "apply Nat.succ"}][start];
            proof = LeanToTypeTheory[live];
            If[! MatchQ[proof, TypeTheoryProof[_Association]] || Length[proof["CoreGoals"]] =!= 2, Return[False, Block]];
            wrong = LeanTactic["exact (Nat.succ x)"][proof];
            closed = LeanTactic[{"exact x", "rfl"}][proof, "LeanEnvironment" -> $transferLean];
            done = LeanToTypeTheory[LeanTactic[{"exact x", "rfl"}][live]];
            env = TypeTheoryEnvironment[closed["Environment"], {TypeTheoryTheorem["Continued", closed]}];
            script = TypeTheoryToLean[env, "Continued", "ProofStyle" -> "Tactics", "LeanEnvironment" -> $transferLean];
            Length[wrong["CoreGoals"]] === 1
            && FailureQ[LeanTactic["rfl"][wrong]]
            && done["CoreGoals"] === {}
            && closed["CoreGoals"] === {}
            && env["Continued"]["Tactics"] === closed["Tactics"]
            && ! KeyExistsQ[env, "Live.successor"]
            && StringQ[script]
            && StringContainsQ[script, "apply Nat.succ"]
            && StringContainsQ[script, "exact x"]
        ]
        ,
        True
        ,
        TestID -> "Finish-a-partial-function-in-either-system-and-reject-the-wrong-witness"
    ];
    VerificationTest[
        AllTrue[
            {
                {"swap", {"rintro p q ⟨hp,hq⟩", "constructor", "case right => exact hp", "assumption"}},
                {"witness", {"intro n", "apply Exists.intro", "case w => exact n", "rfl"}},
                {"witness", {"intro n", "apply Exists.intro", "rfl"}},
                {"functions", {"intro n", "refine ⟨fun x => ?_, fun y => ?_, ?_⟩", "have a := x", "rotate_left", "have b := y", "exact b", "rotate_left", "exact a", "rfl"}},
                {"poly", {"intro A a", "rfl"}},
                {"simple", {"skip", "trivial"}},
                {"arithmetic", {"native_decide"}}
            }
            ,
            Function[case,
                Block[{native, tt, env},
                    native = LeanTactic[Last[case]][LeanState[$transferLean, "Live." <> First[case]]];
                    tt = LeanToTypeTheory[native];
                    If[! MatchQ[tt, TypeTheoryProof[_Association]] || tt["CoreGoals"] =!= {}, Return[False, Block]];
                    env = TypeTheoryEnvironment[
                        tt["Environment"],
                        {Construct[TypeTheoryTheorem, "Saved", First[tt]["Statement"], tt, "UniverseParameters" -> (First /@ First[tt]["UniverseParameters"])]}
                    ];
                    KeyExistsQ[env, "Saved"]
                    && env["Saved"]["Tactics"] === tt["Tactics"]
                    && If[First[case] === "arithmetic", Length[native["Axioms"]] === 1 && KeyExistsQ[TypeTheoryAxiomClosure[tt], First[native["Axioms"]]], True]
                ]
            ]
        ]
        ,
        True
        ,
        TestID -> "Recheck-branches-dependent-witnesses-universes-guards-and-native-assumptions"
    ];
    VerificationTest[
        AllTrue[
            {"native_decide", "decide +native"}
            ,
            Function[cmd,
                Block[{state, proof, env, source, recovered, checked},
                    state = LeanTactic[cmd][LeanState[$transferLean, "Live.arithmetic"]];
                    proof = LeanToTypeTheory[state];
                    If[! MatchQ[proof, TypeTheoryProof[_Association]] || proof["CoreGoals"] =!= {}, Return[False, Block]];
                    env = TypeTheoryEnvironment[proof["Environment"], {TypeTheoryTheorem["Computed", proof]}];
                    source = TypeTheoryToLean[env, "Computed", "ProofStyle" -> "Tactics", "LeanEnvironment" -> $transferLean];
                    recovered = Block[{Wolfram`LeanLink`Private`$issuedSteps = <||>},
                        TypeTheoryToLean[env, "Computed", "ProofStyle" -> "Tactics", "LeanEnvironment" -> $transferLean]
                    ];
                    If[! AllTrue[{source, recovered}, StringQ[#] && StringFreeQ[#, "LeanLinkState." | "axiom " | "sorry"]&], Return[False, Block]];
                    checked = LeanImportString["import Lean\n" <> recovered];
                    If[! MatchQ[checked, _LeanEnvironment], Return[False, Block]];
                    WithCleanup[
                        StringContainsQ[source, cmd]
                        && StringContainsQ[recovered, "TypeTheory step"]
                        && MatchQ[checked["TypeTheory.Computed"]["Axioms"], {s_String} /; StringStartsQ[s, "TypeTheory.Computed._native."]]
                        && MatchQ[checked["TypeTheory.Computed"]["KernelCheck"], _Success]
                        ,
                        LeanFreeEnvironment[checked]
                    ]
                ]
            ]
        ]
        ,
        True
        ,
        TestID -> "Recompute-a-native-step-after-transfer-with-and-without-live-command-history"
    ];
    VerificationTest[
        Block[{state, proof, env, source, native},
            state = LeanTactic[{"intro x y", "bv_decide"}][LeanState[$transferLean, "Live.bits"]];
            proof = LeanToTypeTheory[state];
            If[! MatchQ[proof, TypeTheoryProof[_Association]] || proof["CoreGoals"] =!= {} || KeyExistsQ[proof["Environment"], "Live.bits"], Return[False, Block]];
            native = Select[Keys[TypeTheoryAxiomClosure[proof]], StringQ[#] && StringContainsQ[#, "._native."]&];
            env = TypeTheoryEnvironment[proof["Environment"], {TypeTheoryTheorem["Bits", proof]}];
            source = TypeTheoryToLean[env, "Bits", "ProofStyle" -> "Tactics", "LeanEnvironment" -> $transferLean];
            MatchQ[native, {name_String} /; StringContainsQ[name, ".bv_decide."]]
            && ! FreeQ[proof["Tactics"], name_String /; StringContainsQ[name, "._cert_def_"]]
            && FreeQ[proof["Tactics"], "String.ofList"]
            && StringQ[source]
            && StringContainsQ[source, "bv_decide"]
            && StringFreeQ[source, "LeanLinkState." | "axiom " | "sorry"]
            && MatchQ[
                Block[{Wolfram`LeanLink`Private`$issuedSteps = <||>},
                    TypeTheoryToLean[env, "Bits", "ProofStyle" -> "Tactics", "LeanEnvironment" -> $transferLean]
                ]
                ,
                Failure["LeanTacticCertificate", _]
            ]
        ]
        ,
        True
        ,
        TestID -> "A-bit-vector-decision-refers-to-its-certificate-as-a-checked-definition"
    ]
    ,
    VerificationTest[MatchQ[LeanToTypeTheory[$transferOpen], Failure["RefineUnavailable", _]], True, TestID -> "Open-assignments-require-Refine"]
]

LeanFreeEnvironment[$transferLean]

VerificationTest[
    MatchQ[LeanToTypeTheory[$transferOpen], Failure["NoHandle", _]] && MatchQ[LeanTacticReplay[$transferMacro], Failure["NoHandle", _]],
    True,
    TestID -> "A-released-state-cannot-read-the-history-of-a-new-environment"
]

Clear[$transferStart, $transferOpen, $transferLean, $transferMacro, $transferSelf, $transferQuestion]

EndTestSection[]
