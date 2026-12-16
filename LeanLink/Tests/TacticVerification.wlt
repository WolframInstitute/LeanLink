BeginTestSection["TacticVerification"]

Needs["WolframInstitute`TypeTheory`"]

$identityProof = TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[p, p]], {TypeTheoryTactic["Introduce", p, h], TypeTheoryTactic["Assumption"]}]

$identityEnv = TypeTheoryEnvironment[$identityProof["Environment"], {TypeTheoryTheorem[CheckedIdentity, $identityProof]}]

$realProof = "theorem TypeTheory.CheckedIdentity : ∀ p : Prop, p → p := by intro p h; exact h\n"

$otherProof = "theorem TypeTheory.CheckedIdentity : True := by trivial\n"

$extraProof = "axiom unexpected : ∀ p : Prop, p → p\ntheorem TypeTheory.CheckedIdentity : ∀ p : Prop, p → p := by exact unexpected\n"

(* Keep the original theorem and its recorded actions intact. Only the
   candidate source changes after printing and before verification. *)
candidateExport[source_String] := Internal`InheritedBlock[
    {Wolfram`LeanLink`Private`declarationSource}
    ,
    Wolfram`LeanLink`Private`declarationSource[_] := source;
    Quiet[TypeTheoryToLean[$identityEnv, CheckedIdentity, "ProofStyle" -> "Tactics"], LeanImport::err]
]

VerificationTest[
    With[{source = TypeTheoryToLean[$identityEnv, CheckedIdentity, "ProofStyle" -> "Tactics"]},
        StringQ[source] && StringContainsQ[source, ":= by"] && StringFreeQ[source, "example "] && candidateExport[$realProof] === $realProof
    ]
    ,
    True
    ,
    TestID -> "Lean-rechecks-the-original-type-without-exposing-the-verification-example"
]

VerificationTest[
    AllTrue[
        {$otherProof, $extraProof}
        ,
        Function[source,
            With[{env = LeanImportString[source]},
                WithCleanup[MatchQ[env["TypeTheory.CheckedIdentity"]["KernelCheck"], _Success] && FreeQ[env["TypeTheory.CheckedIdentity"]["Axioms"], "sorryAx"], LeanFreeEnvironment[env]]
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "Lean-independently-accepts-both-control-proofs"
]

VerificationTest[MatchQ[candidateExport[$otherProof], Failure["LeanTacticExportCheck", _]], True, TestID -> "Reject-a-checked-proof-of-a-different-proposition-under-the-right-name"]

VerificationTest[MatchQ[candidateExport[$extraProof], Failure["LeanTacticExportCheck", _]], True, TestID -> "Reject-a-checked-proof-using-a-new-assumption-even-without-sorryAx"]

Clear[$identityProof, $identityEnv, $realProof, $otherProof, $extraProof, candidateExport]

EndTestSection[]
