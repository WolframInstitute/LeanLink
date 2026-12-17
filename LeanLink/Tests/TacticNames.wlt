BeginTestSection["TacticNames"]

Needs["WolframInstitute`TypeTheory`"]

$namesLean = LeanImportString[{
    "theorem addZero (n : Nat) : n + 0 = n := by",
    "  rw [Nat.add_zero]",
    "",
    "theorem Nat.myStep (n m : Nat) (h : n ≤ m) : n + 1 ≤ m + 1 := by",
    "  exact succ_le_succ h",
    "",
    "theorem introExact : ∀ n : Nat, n ≤ n + 1 := by",
    "  intro n",
    "  exact Nat.le_succ _",
    "",
    "theorem andTrueIff (p : Prop) : (p ∧ True) ↔ p := by",
    "  rw [and_true]",
    "",
    "theorem ltIff (a b : Nat) : a < b + 1 ↔ a ≤ b := by",
    "  rw [Nat.lt_add_one_iff]"
}]

$namesTheorems = {"addZero", "Nat.myStep", "introExact", "andTrueIff", "ltIff"}

$namesPlain = LeanTacticReplay[$namesLean, $namesTheorems, Method -> "Refine"]

$namesNamed = LeanTacticReplay[$namesLean, $namesTheorems, Method -> "Refine", "NamedTactics" -> True]

VerificationTest[
    Replace[{$namesPlain, $namesNamed}, {a_Association /; SubsetQ[Keys[a], {"Environment", "Proofs"}] :> True, f_Failure :> {f[[1]], f["Message"]}}, {1}]
    ,
    {True, True}
    ,
    TestID -> "Both-replays-give-the-environment-and-the-proofs"
]

namedOf[name_] := Select[$namesNamed["Proofs"][name]["Steps"], KeyExistsQ[#, "Named"]&][[All, "Named"]]

VerificationTest[
    AssociationQ[$namesPlain] && AssociationQ[$namesNamed] && AllTrue[
        $namesTheorems,
        Function[name,
            With[{plain = $namesPlain["Proofs"][name], named = $namesNamed["Proofs"][name]},
                named["Proof"]["Goals"] === {} && named["Tactics"] === plain["Tactics"] && FreeQ[plain["Steps"], "Named"]
                && (KeyDrop[#, "Named"]& /@ named["Steps"]) === plain["Steps"]
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "Named-tactics-are-opt-in-and-leave-the-checked-script-unchanged"
]

VerificationTest[
    MemberQ[namedOf["addZero"], KeyValuePattern[{"Lean" -> "rw [Nat.add_zero]", "Reading" -> "Text", "Tactics" -> {TypeTheoryTactic["Rewrite", "Nat.add_zero", "LeftToRight"]}}]]
    ,
    True
    ,
    TestID -> "A-rewrite-rule-reads-as-the-named-Rewrite"
]

VerificationTest[
    SelectFirst[namedOf["Nat.myStep"], #["Lean"] === "exact succ_le_succ h"&][["Reading"]]
    ,
    "Namespace"
    ,
    TestID -> "A-name-resolves-under-the-namespace-of-the-theorem"
]

VerificationTest[
    {#["Lean"], #["Tactics"]}& /@ namedOf["introExact"]
    ,
    {{"intro n", {TypeTheoryTactic["Introduce", "n"]}}, {"exact Nat.le_succ _", {TypeTheoryTactic["Apply", "Nat.le_succ"]}}}
    ,
    TestID -> "Intro-reads-as-Introduce-and-exact-with-inferred-arguments-as-Apply"
]

VerificationTest[
    MemberQ[namedOf["andTrueIff"], KeyValuePattern[{"Lean" -> "]", "Tactics" -> {TypeTheoryTactic["Apply", "Iff.refl"]}}]]
    ,
    True
    ,
    TestID -> "The-closing-rfl-of-rw-proves-an-iff-by-Iff-refl"
]

VerificationTest[
    Cases[namedOf["ltIff"], KeyValuePattern[{"Lean" -> lean_, "Reading" -> reading_, "Tactics" -> {TypeTheoryTactic[head_, ___], ___}}] :> {lean, reading, head}]
    ,
    {{"rw [Nat.lt_add_one_iff]", "Elaborated", "Rewrite"}, {"]", "Text", "Apply"}}
    ,
    TestID -> "An-iff-rule-rewrites-with-its-arguments-from-the-checked-step"
]

VerificationTest[
    AllTrue[
        Catenate[namedOf /@ $namesTheorems],
        Function[named, MemberQ[{"Identical", "Equal", "WithClosingRfl"}, named["Match"]] && MatchQ[named["Tactics"], {__TypeTheoryTactic}]]
    ]
    ,
    True
    ,
    TestID -> "Every-named-tactic-records-how-its-goals-matched"
]

VerificationTest[
    Replace[LeanTacticReplay[$namesLean, {"addZero"}, Method -> "StepLemmas", "NamedTactics" -> True], f_Failure :> f[[1]]]
    ,
    "NamedTacticsNeedRefine"
    ,
    TestID -> "Named-tactics-need-the-refinement-method"
]

LeanFreeEnvironment[$namesLean]

EndTestSection[]
