BeginTestSection["TacticExtensions"]

Needs["WolframInstitute`TypeTheory`"]

(* A new elaborator can make an assignment without invoking any built-in
   tactic. LeanLink must still extract the assignment and check its type. *)
$extensionSource = "import Lean
open Lean Elab Tactic
elab \"assign_test \" t:term : tactic => withMainContext do
  let value ← Term.elabTermAndSynthesize t none
  let target ← getMainGoal
  target.assign (← instantiateMVars value)
"

$extensionEnv = LeanImportString[$extensionSource]

$extensionProof = LeanImportString[$extensionEnv, "theorem customAssignment (P : Prop) (h : P) : P := by
  assign_test h

theorem renamed (P : Prop) (_ : P) : P := by
  rename_i h
  assign_test h
"]

VerificationTest[
    $extensionReplay = LeanTacticReplay[$extensionProof, {"customAssignment", "renamed"}];
    AssociationQ[$extensionReplay] && AllTrue[
        Values[$extensionReplay["Proofs"]],
        Function[item, item["Proof"]["Goals"] === {} && item["Axioms"] === {} && ! KeyExistsQ[item["Proof"]["Environment"], item["Name"]]]
    ] && Lookup[$extensionReplay["Proofs"]["renamed"]["Steps"], "Source"] === {"rename_i h", "assign_test h"}
    ,
    True
    ,
    TestID -> "Unregistered-Lean-elaborator-and-renamed-inaccessible-local-have-checked-source-steps"
]

VerificationTest[
    With[{source = TypeTheoryToLean[$extensionReplay["Environment"], {"customAssignment", "renamed"}, "ProofStyle" -> "Tactics", "LeanEnvironment" -> $extensionProof]},
        StringQ[source] && StringCount[source, "assign_test h"] === 2 && StringContainsQ[source, "rename_i h"]
    ]
    ,
    True
    ,
    TestID -> "Custom-tactic-commands-recompile-with-their-original-imports"
]

If[ MemberQ[TypeTheoryProof[True]["Properties"], "CoreGoals"],
    VerificationTest[
        Block[{goal, started, checked, env, source},
            goal = TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[p, p]], TypeTheoryEnvironment["Prelude"]];
            started = TypeTheoryTactic["Introduce", p, h][goal];
            checked = LeanTactic["assign_test h"][started, "LeanEnvironment" -> $extensionEnv];
            env = TypeTheoryEnvironment[checked["Environment"], {TypeTheoryTheorem[CustomIdentity, checked]}];
            source = TypeTheoryToLean[env, CustomIdentity, "ProofStyle" -> "Tactics", "LeanEnvironment" -> $extensionEnv];
            StringQ[source] && StringContainsQ[source, "assign_test h"] && checked["CoreGoals"] === {} && env[CustomIdentity]["Tactics"] === checked["Tactics"]
        ]
        ,
        True
        ,
        TestID -> "Interactive-elaborator-assignment-in-a-TypeTheory-context"
    ];
    VerificationTest[
        With[{goal = TypeTheoryProof[False, TypeTheoryEnvironment["Prelude"]]},
            MatchQ[LeanTactic["assign_test True.intro"][goal, "LeanEnvironment" -> $extensionEnv], Failure["TacticStepRejected", KeyValuePattern["Reason" -> "TypeMismatch"]]]
        ]
        ,
        True
        ,
        TestID -> "TypeTheory-rejects-a-foreign-elaborators-ill-typed-assignment"
    ]
]

LeanFreeEnvironment[$extensionProof]

LeanFreeEnvironment[$extensionEnv]

Clear[$extensionSource, $extensionProof, $extensionEnv, $extensionReplay]

EndTestSection[]
