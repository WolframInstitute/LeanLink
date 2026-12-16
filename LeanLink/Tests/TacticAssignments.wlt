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
        && AllTrue[{"cases h", "case intro hp hq =>", "have copy : p := by", "change (Eq n n)", "revert n"}, StringContainsQ[source, #]&]
        && AllTrue[{"Intuitionistic", "Classical", "Ring", "Automatic", "FindProof"}, StringContainsQ[source, "  " <> # <> "\n"]&]
    ]
    ,
    True
    ,
    TestID -> "TypeTheory-assignments-export-elimination-local-steps-and-search-results-to-Lean"
]

VerificationTest[
    Block[{proof, env, source},
        proof = TypeTheoryProof[
            ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Implies[Or[And[p, q], And[q, p]], And[p, q]]]
            ,
            $assignmentPrelude
            ,
            {
                "Introduce"[p, q, h],
                "Cases"[h],
                "Introduce"[a],
                "Cases"[a],
                "Introduce"[hp, hq],
                "Constructor",
                "Exact"[hp],
                "Exact"[hq],
                "Introduce"[a],
                "Cases"[a],
                "Introduce"[hq, hp],
                "Constructor",
                "Exact"[hp],
                "Exact"[hq]
            }
        ];
        If[! MatchQ[proof, _TypeTheoryProof] || proof["Goals"] =!= {}, Return[False, Block]];
        env = TypeTheoryEnvironment[$assignmentPrelude, {TypeTheoryTheorem[NestedCases, proof]}];
        source = TypeTheoryToLean[env, NestedCases, "ProofStyle" -> "Tactics"];
        StringQ[source]
        && StringFreeQ[source, "sorry" | "let leanLinkGoal"]
        && StringContainsQ[source, "case inl a =>\n    cases a\n    case intro hp hq =>"]
        && StringContainsQ[source, "case inr a =>\n    cases a\n    case intro hq hp =>"]
        && StringCount[source, "exact hp\n      exact hq"] === 2
    ]
    ,
    True
    ,
    TestID -> "Nested-eliminations-bind-names-separately-in-each-sibling"
]

VerificationTest[
    Block[{proof, env, source},
        proof = TypeTheoryProof[
            ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, And[0 + n == n, 0 + m == m]]
            ,
            $assignmentPrelude
            ,
            {
                "Introduce"[n, m],
                "Constructor",
                "Induction"[n],
                "Reflexivity",
                "Introduce"[k],
                "Introduce"[ih],
                "Exact"["equalityCongruence"["successor", ih]],
                "Induction"[m],
                "Reflexivity",
                "Introduce"[k, ih],
                "Exact"["equalityCongruence"["successor", ih]]
            }
        ];
        If[! MatchQ[proof, _TypeTheoryProof] || proof["Goals"] =!= {}, Return[False, Block]];
        env = TypeTheoryEnvironment[$assignmentPrelude, {TypeTheoryTheorem[SiblingInductions, proof]}];
        source = TypeTheoryToLean[env, SiblingInductions, "ProofStyle" -> "Tactics"];
        StringQ[source]
        && StringFreeQ[source, "sorry" | "let leanLinkGoal" | "intro k"]
        && StringCount[source, "case succ k ih =>"] === 2
        && StringContainsQ[source, "induction n\n  case zero =>"]
        && StringContainsQ[source, "induction m\n  case zero =>"]
    ]
    ,
    True
    ,
    TestID -> "Two-inductions-with-independent-open-siblings-and-split-introductions"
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
