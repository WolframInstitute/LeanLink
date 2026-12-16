BeginTestSection["TacticDecisions"]

Needs["WolframInstitute`TypeTheory`"]

$decisionSource = Import[FileNameJoin[{Wolfram`LeanLink`Private`$PacletRoot, "Tests", "Fixtures", "TacticDecisions.lean"}], "Text", CharacterEncoding -> "UTF-8"]

$decisionLean = LeanImportString[$decisionSource, "LoadExtensions" -> False]

$decisionNames = ("BridgeExercise." <> #&) /@ {"kernelDecision", "nativeDecision", "bitDecision", "bitNormalization"}

VerificationTest[
    $decisions = LeanTacticReplay[$decisionLean, $decisionNames];
    With[{proofs = $decisions["Proofs"]},
        AssociationQ[proofs] && Keys[proofs] === $decisionNames && AllTrue[
            $decisionNames
            ,
            Function[name,
                With[{entry = proofs[name]},
                    MatchQ[entry["KernelCheck"], _Success]
                    && entry["Proof"]["Goals"] === {}
                    && ! KeyExistsQ[entry["Proof"]["Environment"], name]
                    && Sort[entry["Axioms"]] === Sort[$decisionLean[name]["Axioms"]]
                    && FreeQ[entry["Axioms"], "sorryAx"]
                    && $decisions["Environment"][name]["Tactics"] === entry["Tactics"]
                ]
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "Kernel-and-native-decisions-have-checked-scripts-with-Lean-axiom-lists"
]

VerificationTest[
    Block[{proofs, assumptions, native},
        proofs = Values[$decisions["Proofs"]];
        assumptions = Lookup[proofs, "Axioms"];
        native = Select[#, StringContainsQ["._native."]]& /@ assumptions;
        First[assumptions] === {} && Length /@ native === {0, 1, 1, 0} && StringContainsQ[First[native[[2]]], ".native_decide."] && StringContainsQ[First[native[[3]]], ".bv_decide."] && MapThread[
            Function[{entry, expected}, Sort[Select[Keys[TypeTheoryAxiomClosure[entry["Proof"]]], StringQ[#] && StringContainsQ[#, "._native."]&]] === Sort[expected]],
            {proofs, native}
        ] === ConstantArray[True, 4]
    ]
    ,
    True
    ,
    TestID -> "TypeTheory-retains-the-native-computation-assumptions-for-both-decision-procedures"
]

VerificationTest[
    TypeTheoryToLean[$decisions["Environment"], $decisionNames, "ProofStyle" -> "Tactics", "LeanEnvironment" -> $decisionLean] === $decisionSource,
    True,
    TestID -> "Recompiling-the-original-decisions-preserves-the-axiom-closure"
]

LeanFreeEnvironment[$decisionLean]

Clear[$decisionSource, $decisionLean, $decisionNames, $decisions]

EndTestSection[]
