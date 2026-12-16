BeginTestSection["TacticSearch"]

(* A search can fill Lean's imported-lemma index during the first elaboration.
   The second elaboration then uses fewer internal metavariables. *)
$searchText = "import Lean\n\ntheorem searchRewrite (x y : Nat) (h : x = y) : Nat.succ x = Nat.succ y := by\n  rw?\n"

$searchEnv = LeanImportString[$searchText, "LoadExtensions" -> False]

VerificationTest[
    $searchFirst = LeanTacticReplay[$searchEnv, "searchRewrite"];
    With[{second = LeanTacticReplay[$searchEnv, "searchRewrite", "Trace" -> $searchFirst["Trace"]]},
        AssociationQ[second]
        && second["Proof"]["Goals"] === {}
        && ! KeyExistsQ[second["Proof"]["Environment"], "searchRewrite"]
        && second["Tactics"] === $searchFirst["Tactics"]
        && second["Trace"] === $searchFirst["Trace"]
        && second["Steps"] === $searchFirst["Steps"]
        && MemberQ[Lookup[second["Steps"], "Source"], "rw?"]
    ]
    ,
    True
    ,
    TestID -> "Lean-search-goals-and-WXF-references-are-stable-after-a-cache-hit"
]

VerificationTest[
    With[{trace = $searchFirst["Trace"]},
        MatchQ[LeanTacticReplay[$searchEnv, "searchRewrite", "Trace" -> ReplacePart[trace, {Key["events"], 1, Key["before"]} -> {"absent"}]], Failure["TacticTraceMismatch", _]]
    ]
    ,
    True
    ,
    TestID -> "An-incorrect-goal-link-still-invalidates-a-search-proof"
]

VerificationTest[
    TypeTheoryToLean[$searchFirst["Environment"], "searchRewrite", "ProofStyle" -> "Tactics", "LeanEnvironment" -> $searchEnv] === $searchText,
    True,
    TestID -> "Recompilation-retains-the-authored-search-tactic"
]

LeanFreeEnvironment[$searchEnv]

Clear[$searchEnv, $searchFirst, $searchText]

EndTestSection[]
