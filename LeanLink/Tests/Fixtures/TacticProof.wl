$proofText = Import[FileNameJoin[{Wolfram`LeanLink`Private`$PacletRoot, "Tests", "Fixtures", "TacticProof.lean"}], "Text", CharacterEncoding -> "UTF-8"]

$proofLean = LeanImportString[$proofText]

$proofNames = {
    "usesEarlier",
    "inductionInline",
    "inductionZeroFirst",
    "laterGoal",
    "witnessFirst",
    "swapProof",
    "simpLocal",
    "simpDischarge",
    "haveProof",
    "splitCases",
    "byCasesProof",
    "calcProof",
    "convProof",
    "chooseProof",
    "deferredProof",
    "plugin",
    "lambdaExample",
    "param",
    "computedProof",
    "easyOmega",
    "twoTactics",
    "splitEquation",
    "recursiveProof",
    "recursiveSimp",
    "recursiveSection"
}
