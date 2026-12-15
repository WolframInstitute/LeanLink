BeginTestSection["TacticAssignments"]

Needs["WolframInstitute`TypeTheory`"]

$assignmentPrelude = TypeTheoryEnvironment["Prelude"]

(* A tactic such as FindProof has no Lean command with the same semantics.
   The generated local proofs come from the individual assignments made by
   rerunning the script, before adding its theorem to the environment. *)
$assignmentExamples = {
    TypeTheoryTheorem[
        FlipAnd
        ,
        TypeTheoryProof[
            ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Implies[And[p, q], And[q, p]]],
            $assignmentPrelude,
            {"Introduce"[p, q, h], "Cases"[h], "Introduce"[hp, hq], "Constructor", "Exact"[hq], "Exact"[hp]}
        ]
    ]
    ,
    TypeTheoryTheorem[HaveCopy, TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[p, p]], $assignmentPrelude, {"Introduce"[p, h], "Have"[copy, p], "Assumption", "Exact"[copy]}]]
    ,
    TypeTheoryTheorem[IdentityChange, TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], $assignmentPrelude, {"Introduce"[n], "Change"[n == n], "Reflexivity"}]]
    ,
    TypeTheoryTheorem[IdentityGeneralize, TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n == n], $assignmentPrelude, {"Introduce"[n], "Generalize"[n], "Introduce"[a], "Reflexivity"}]]
    ,
    TypeTheoryTheorem[
        SLogic
        ,
        TypeTheoryProof[
            ForAll[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]], Typed[c, TypeUniverse[0]]}, Implies[Implies[a, Implies[b, c]], Implies[Implies[a, b], Implies[a, c]]]],
            $assignmentPrelude,
            {"Introduce"[a, b, c], "Intuitionistic"}
        ]
    ]
    ,
    TypeTheoryTheorem[ClassicalLaw, TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, Or[p, Not[p]]], $assignmentPrelude, {"Introduce"[p], "Classical"}]]
    ,
    TypeTheoryTheorem[RingLaw, TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + n == 2 n], $assignmentPrelude, {"Introduce"[n], "Ring"}]]
    ,
    TypeTheoryTheorem[TruthAuto, TypeTheoryProof[2 + 2 == 4, $assignmentPrelude, {TypeTheoryTactic[Automatic]}]]
    ,
    TypeTheoryTheorem[SimpleSearch, TypeTheoryProof[ForAll[{Typed[x, NonNegativeIntegers]}, x == x], $assignmentPrelude, {"FindProof"}]]
}

VerificationTest[
    Block[{env, names, source},
        names = {FlipAnd, HaveCopy, IdentityChange, IdentityGeneralize, SLogic, ClassicalLaw, RingLaw, TruthAuto, SimpleSearch};
        env = TypeTheoryEnvironment[$assignmentPrelude, $assignmentExamples];
        source = TypeTheoryToLean[env, names, "ProofStyle" -> "Tactics"];
        StringQ[source]
        && StringFreeQ[source, "sorry"]
        && StringContainsQ[source, "let leanLinkGoal"]
        && AllTrue[{"Cases", "Have", "Change", "Generalize", "Intuitionistic", "Classical", "Ring", "Automatic", "FindProof"}, StringContainsQ[source, "  " <> # <> "\n"]&]
    ]
    ,
    True
    ,
    TestID -> "TypeTheory-assignments-export-elimination-local-steps-and-search-results-to-Lean"
]

VerificationTest[
    With[{env = TypeTheoryEnvironment[$assignmentPrelude, {TypeTheoryTheorem[SelfReference, 1 == 1, "equalityReflexivity"[1], "Tactics" -> {TypeTheoryTactic["Exact", SelfReference]}]}]},
        MatchQ[TypeTheoryToLean[env, SelfReference, "ProofStyle" -> "Tactics"], Failure["TacticExportReplay", _]]
    ]
    ,
    True
    ,
    TestID -> "A-tactic-cannot-prove-its-own-theorem-by-reference"
]

VerificationTest[
    With[{env = TypeTheoryEnvironment[$assignmentPrelude, {TypeTheoryTheorem[WrongReplay, 1 == 1, "equalityReflexivity"[1], "Tactics" -> {TypeTheoryTactic["Assumption"]}]}]},
        MatchQ[TypeTheoryToLean[env, WrongReplay, "ProofStyle" -> "Tactics"], Failure["TacticExportReplay", _]]
    ]
    ,
    True
    ,
    TestID -> "The-intact-final-proof-does-not-hide-a-failing-tactic"
]

EndTestSection[]
