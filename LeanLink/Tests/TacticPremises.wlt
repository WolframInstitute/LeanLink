BeginTestSection["TacticPremises"]

Needs["WolframInstitute`TypeTheory`"]

$premiseSource = "import Lean\n\ntheorem savedFact : True := by trivial\ntheorem useSaved : True := by exact savedFact\n"

$premiseHandle = LeanImportString[$premiseSource, "LoadExtensions" -> False]

$premiseID = Information[$premiseHandle, "Handle"]

$premiseResult = LeanTacticReplay[$premiseHandle, "useSaved"]

$premiseSeed = Wolfram`LeanLink`Private`handleInfo[$premiseID, "ReplayPremises"]

VerificationTest[
    MatchQ[$premiseSeed, {_List, TypeTheoryEnvironment[_Symbol]}]
    && MemberQ[First[$premiseSeed], "savedFact"]
    && ! MemberQ[First[$premiseSeed], "useSaved"]
    && KeyExistsQ[Last[$premiseSeed], "savedFact"]
    && ! KeyExistsQ[Last[$premiseSeed], "useSaved"]
    && AllTrue[Lookup[$premiseResult["Steps"], "Lemma", {}], ! StringQ[#] || ! KeyExistsQ[Last[$premiseSeed], #]&]
    ,
    True
    ,
    TestID -> "Only-the-checked-premises-remain-available-to-the-source-handle"
]

VerificationTest[
    TypeTheoryToLean[$premiseResult["Environment"], "useSaved", "ProofStyle" -> "Tactics", "LeanEnvironment" -> $premiseHandle] === $premiseSource
    && Wolfram`LeanLink`Private`handleInfo[$premiseID, "ReplayPremises"] === $premiseSeed
    ,
    True
    ,
    TestID -> "Export-reuses-the-checked-premises-and-independently-compiles-the-script"
]

VerificationTest[
    Block[{env = $premiseResult["Environment"], altered},
        altered = TypeTheoryEnvironment[TypeTheoryEnvironment[], Normal[env] /. HoldPattern[TypeTheoryTheorem["savedFact", ___]] :> TypeTheoryAxiom["savedFact", "True"]];
        altered["useSaved"]["Tactics"] === env["useSaved"]["Tactics"]
        && MatchQ[TypeTheoryToLean[altered, "useSaved", "ProofStyle" -> "Tactics", "LeanEnvironment" -> $premiseHandle], Failure["TacticDependencyMismatch", _]]
    ]
    ,
    True
    ,
    TestID -> "A-warm-recheck-still-rejects-a-dependency-changed-to-an-axiom"
]

VerificationTest[
    Block[{next = LeanTacticReplay[$premiseHandle, "savedFact"], seed},
        seed = Wolfram`LeanLink`Private`handleInfo[$premiseID, "ReplayPremises"];
        AssociationQ[next] && ! KeyExistsQ[next["Proof"]["Environment"], "savedFact"] && ! KeyExistsQ[Last[seed], "savedFact"] && seed =!= $premiseSeed
    ]
    ,
    True
    ,
    TestID -> "A-dependency-selected-as-the-next-target-is-proved-from-a-fresh-seed"
]

LeanFreeEnvironment[$premiseHandle]

VerificationTest[Wolfram`LeanLink`Private`handleInfo[$premiseID, "ReplayPremises"] === None, True, TestID -> "Releasing-the-source-handle-drops-its-checked-premises"]

Clear[$premiseSource, $premiseHandle, $premiseID, $premiseResult, $premiseSeed]

EndTestSection[]
