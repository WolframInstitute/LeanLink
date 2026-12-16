BeginTestSection["TacticRecursion"]

Needs["WolframInstitute`TypeTheory`"]

$recursiveSource = Import[FileNameJoin[{Wolfram`LeanLink`Private`$PacletRoot, "Tests", "Fixtures", "TacticRecursion.lean"}], "Text", CharacterEncoding -> "UTF-8"]

$recursiveLean = LeanImportString[$recursiveSource]

$recursiveNames = ("Sample." <> #)& /@ {"evenSide", "oddSide", "leftSide", "rightSide", "directSelf", "directCases", "termCases", "match_coefficients", "localWitness", "indexed"}

VerificationTest[
    $recursiveBatch = LeanTacticReplay[$recursiveLean, All];
    AssociationQ[$recursiveBatch] && Sort[Keys[$recursiveBatch["Proofs"]]] === Sort[$recursiveNames] && AllTrue[
        $recursiveNames
        ,
        Function[name,
            With[{r = $recursiveBatch["Proofs"][name]},
                r["Proof"]["Goals"] === {}
                && r["Tactics"] === $recursiveBatch["Environment"][name]["Tactics"]
                && FreeQ[r["Axioms"], "sorryAx"]
                && MatchQ[r["KernelCheck"], _Success]
                && AllTrue[$recursiveNames, ! KeyExistsQ[r["Proof"]["Environment"], #]&]
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "Recursion-with-no-member-of-the-family-imported-as-a-premise"
]

VerificationTest[
    AllTrue[
        Partition[Take[$recursiveNames, 4], 2]
        ,
        Function[family,
            AllTrue[
                family
                ,
                Function[name,
                    With[{steps = $recursiveBatch["Proofs"][name]["Steps"]},
                        Cases[steps, KeyValuePattern[{"Mutual" -> group_}] :> group] === {family} && Sort[Cases[steps, KeyValuePattern[{"callee" -> c_}] :> c, Infinity]] === Sort[family]
                    ]
                ]
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "Recursive-calls-keep-callee-identities-even-when-their-types-are-equal"
]

VerificationTest[
    Block[{name = First[$recursiveNames], trace, altered},
        trace = $recursiveBatch["Proofs"][name]["Trace"];
        altered = trace /. row : KeyValuePattern[{"callee" -> "Sample.oddSide"}] :> Join[row, <|"callee" -> name|>];
        altered =!= trace && MatchQ[LeanTacticReplay[$recursiveLean, name, "Trace" -> altered], Failure["TacticTraceMismatch", _]]
    ]
    ,
    True
    ,
    TestID -> "A-different-recursive-callee-cannot-use-the-original-proof"
]

VerificationTest[
    With[{results = $recursiveBatch["Proofs"]},
        And @@ MapThread[
            Function[{name, size},
                With[{proof = results[name]},
                    Length[proof["Steps"]] === size && AllTrue[proof["Steps"], IntegerQ[#["SourceEvent"]]&] && proof["Axioms"] === {}
                ]
            ]
            ,
            {{"Sample.match_coefficients", "Sample.localWitness"}, {3, 2}}
        ]
    ]
    ,
    True
    ,
    TestID -> "Let-rec-captures-the-local-arguments-and-universes-but-never-the-theorem"
]

VerificationTest[
    With[{proof = $recursiveBatch["Proofs"]["Sample.indexed"]},
        Lookup[proof["Steps"], "Source"] === {"rfl"} && MemberQ[Lookup[proof["Trace"]["signatureEvents"], "source"], "by exact Nat.lt_succ_self n"]
    ]
    ,
    True
    ,
    TestID -> "Tactics-inside-the-statement-do-not-replace-the-proof-of-that-statement"
]

VerificationTest[
    TypeTheoryToLean[$recursiveBatch["Environment"], $recursiveNames, "ProofStyle" -> "Tactics", "LeanEnvironment" -> $recursiveLean] === $recursiveSource,
    True,
    TestID -> "Both-mutual-blocks-and-all-direct-recursive-proofs-recompile"
]

LeanFreeEnvironment[$recursiveLean]

Clear[$recursiveSource, $recursiveLean, $recursiveNames, $recursiveBatch]

EndTestSection[]
