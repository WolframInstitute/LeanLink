BeginTestSection["TacticGoals"]

Needs["WolframInstitute`TypeTheory`"]

$freshGoal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], TypeTheoryEnvironment["Prelude"]]

$goalScript = "by\n  intro n\n  induction n with\n  | succ k ih => exact congrArg Nat.succ ih\n  | zero => rfl"

VerificationTest[
    $fromGoal = LeanTacticReplay[$freshGoal, $goalScript, "Name" -> "ZeroLeftIdentity"];
    AssociationQ[$fromGoal]
    && $fromGoal["Axioms"] === {}
    && $fromGoal["Proof"]["Goals"] === {}
    && First[$fromGoal["Proof"]]["Statement"] === First[$freshGoal]["Statement"]
    && ! KeyExistsQ[$fromGoal["Proof"]["Environment"], "ZeroLeftIdentity"]
    && $fromGoal["Environment"]["ZeroLeftIdentity"]["Tactics"] === $fromGoal["Tactics"]
    && StringEndsQ[$fromGoal["LeanSource"], $goalScript <> "\n"]
    && StringFreeQ[$fromGoal["LeanSource"], {"sorry", "axiom ", "LeanLinkGoalProbe"}]
    ,
    True
    ,
    TestID -> "Lean-induction-starts-from-the-TypeTheory-goal-and-preserves-the-statement"
]

VerificationTest[
    Block[{env = $fromGoal["Environment"], source = $fromGoal["LeanSource"], context},
        context = LeanImportString[source];
        If[! MatchQ[context, _LeanEnvironment], Return[False, Block]];
        WithCleanup[
            Block[{Wolfram`LeanLink`Private`$goalSources = <||>},
                MatchQ[TypeTheoryToLean[env, "ZeroLeftIdentity", "ProofStyle" -> "Tactics"], Failure["TacticOriginRequired", _]]
                && TypeTheoryToLean[env, "ZeroLeftIdentity", "ProofStyle" -> "Tactics", "LeanEnvironment" -> context] === source
                && context["ZeroLeftIdentity"]["Axioms"] === {}
            ]
            ,
            LeanFreeEnvironment[context]
        ]
    ]
    ,
    True
    ,
    TestID -> "Without-the-original-source-in-memory-require-explicit-recompilation"
]

VerificationTest[
    Block[{proof = TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[u]], Typed[x, p]}, x == x], TypeTheoryEnvironment["Prelude"], "UniverseParameters" -> {u}], r},
        r = LeanTacticReplay[proof, "by intro A a; rfl"];
        AssociationQ[r]
        && r["Proof"]["Goals"] === {}
        && First[r["Proof"]]["UniverseParameters"] === First[proof]["UniverseParameters"]
        && First[r["Proof"]]["Statement"] === First[proof]["Statement"]
        && r["Axioms"] === {}
    ]
    ,
    True
    ,
    TestID -> "Polymorphic-goal-retains-the-original-universe-parameters"
]

VerificationTest[
    Block[{env, proof, r},
        env = TypeTheoryEnvironment[TypeTheoryEnvironment["Prelude"], {TypeTheoryAxiom[MyClaim, TypeUniverse[0]], TypeTheoryAxiom[MyFact, MyClaim]}];
        proof = TypeTheoryProof[MyClaim, env];
        r = LeanTacticReplay[proof, "by exact TypeTheory.MyFact", "Include" -> {MyFact}];
        AssociationQ[r] && r["Proof"]["Goals"] === {} && MemberQ[r["Axioms"], "TypeTheory.MyFact"] && TypeTheoryToLean[r["Environment"], r["Name"], "ProofStyle" -> "Tactics"] === r["LeanSource"]
    ]
    ,
    True
    ,
    TestID -> "A-local-assumption-must-be-declared-and-remains-visible-on-export"
]

VerificationTest[
    Block[{lean = LeanImportString["def rawNumber : Nat := 0\n"], seed, goal, result},
        WithCleanup[
            seed = LeanToTypeTheory[lean, {"Nat", "True"}];
            goal = TypeTheoryProof[ForAll[{Typed[n, "Nat"]}, "True"], seed];
            result = LeanTacticReplay[goal, "by intro n; exact True.intro"];
            AssociationQ[result]
            && result["Proof"]["Goals"] === {}
            && result["Axioms"] === {}
            && Information[result["Environment"], "NaturalNumbers"] === Information[seed, "NaturalNumbers"]
            && TypeTheoryToLean[result["Environment"], result["Name"], "ProofStyle" -> "Tactics"] === result["LeanSource"]
            ,
            LeanFreeEnvironment[lean]
        ]
    ]
    ,
    True
    ,
    TestID -> "Lean-goal-over-an-import-keeps-the-imported-natural-number-registration"
]

VerificationTest[
    With[{started = TypeTheoryTactic["Introduce", n][$freshGoal]},
        MatchQ[LeanTacticReplay[started, "by simp"], Failure["FreshTacticGoal", _]]
        && MatchQ[LeanTacticReplay[$freshGoal, "simp"], Failure["LeanByExpected", _]]
        && MatchQ[LeanTacticReplay[$freshGoal, "by sorry"], _Failure]
        && MatchQ[LeanTacticReplay[$freshGoal, $goalScript <> "\ntheorem other : True := by trivial"], Failure["TacticExtraCommands", _]]
        && MatchQ[LeanTacticReplay[$freshGoal, $goalScript, "Include" -> {AbsentFact}], Failure["UnknownConstant", _]]
        && MatchQ[LeanTacticReplay[$freshGoal, $goalScript, "Name" -> "bad name"], Failure["InvalidTheorem", _]]
    ]
    ,
    True
    ,
    TestID -> "Reject-unavailable-premises-admissions-and-extra-commands"
]

VerificationTest[
    Block[{result = LeanTacticReplay[$freshGoal, "by intro n; omega"], prelude, roles},
        prelude = Information[$freshGoal["Environment"], "NaturalNumbers"]["Operations"];
        roles = Information[result["Proof"]["Environment"], "NaturalNumbers"]["Operations"];
        AssociationQ[result]
        && result["Proof"]["Goals"] === {}
        && FreeQ[result["Axioms"], "sorryAx"]
        && Lookup[prelude, {"LessEqual", "Equal"}] === Lookup[roles, {"LessEqual", "Equal"}]
        && First[result["Proof"]]["Statement"] === First[$freshGoal]["Statement"]
    ]
    ,
    True
    ,
    TestID -> "Omega-on-a-prelude-goal-retains-the-registered-natural-number-comparisons"
]

Clear[$freshGoal, $fromGoal, $goalScript]

EndTestSection[]
