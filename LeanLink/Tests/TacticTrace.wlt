BeginTestSection["TacticTrace"]

VerificationTest[
    Block[{directory = CreateDirectory[], file, output, invalid, source, trace, rows, apply, exact, forward, reverse, atHypothesis, bytes, expression, equality, invalidResult},
        WithCleanup[
            file = FileNameJoin[{directory, "TraceFixture.lean"}];
            output = FileNameJoin[{directory, "trace.ndjson"}];
            invalid = FileNameJoin[{directory, "invalid.ndjson"}];
            source = StringRiffle[
                {
                    "namespace TraceFixture",
                    "theorem conjunction (\[Alpha] : Prop) : \[Alpha] -> \[Alpha] /\\ \[Alpha] := by",
                    "  intro h",
                    "  apply And.intro",
                    "  exact h",
                    "  assumption",
                    "theorem zeroAdd (n : Nat) : 0 + n = n := by rw [Nat.zero_add]",
                    "theorem reverseArrow (n : Nat) : n = n := by rw [\[LeftArrow] Nat.zero_add n]",
                    "theorem rewriteAt (n : Nat) (h : 0 + n = 0) : n = 0 := by",
                    "  rw [Nat.zero_add] at h",
                    "  exact h",
                    "end TraceFixture",
                    ""
                }
                ,
                "\n"
            ];
            Export[file, source, "Text", CharacterEncoding -> "UTF-8"];
            trace = LeanTacticTrace[File[file], "TraceFixture", File[output]];
            If[trace =!= File[output], Return[trace, Block]];
            rows = ImportByteArray[ByteArray[ToCharacterCode[#, "UTF-8"]], "RawJSON"]& /@ Import[output, "Lines", CharacterEncoding -> "UTF-8"];
            apply = SelectFirst[rows, Lookup[#, "source"] === "apply And.intro"&];
            exact = SelectFirst[rows, Lookup[#, "source"] === "exact h"&];
            forward = SelectFirst[rows, Lookup[#, "theorem"] === "TraceFixture.zeroAdd" && AssociationQ[#["rewriteRule"]]&];
            reverse = SelectFirst[rows, Lookup[#, "theorem"] === "TraceFixture.reverseArrow" && AssociationQ[#["rewriteRule"]]&];
            atHypothesis = SelectFirst[rows, Lookup[#, "theorem"] === "TraceFixture.rewriteAt" && AssociationQ[#["rewriteRule"]]&];
            bytes = ToCharacterCode[source, "UTF-8"];
            expression = BinaryDeserialize[ByteArray[FromDigits[#, 16]& /@ StringCases[exact["resolvedTerm"]["wxfHex"], Repeated[HexadecimalCharacter, {2}]]]];
            equality = BinaryDeserialize[ByteArray[FromDigits[#, 16]& /@ StringCases[reverse["rewriteRule"]["equality"]["wxfHex"], Repeated[HexadecimalCharacter, {2}]]]];
            Export[file, "theorem unproved : False := by rfl\n", "Text", CharacterEncoding -> "UTF-8"];
            invalidResult = LeanTacticTrace[File[file], "TraceFixture", File[invalid]];
            {
                First[rows]["schema"] === "leanlink-tactic-trace" && Last[rows]["tactics"] === Length[rows] - 2
                ,
                apply["theorem"] === "TraceFixture.conjunction"
                ,
                apply["syntaxOrigin"] === "original" && With[{span = apply["span"]},
                    FromCharacterCode[Take[bytes, {span["startByte"] + 1, span["endByte"]}], "UTF-8"] === "apply And.intro"
                ]
                ,
                MemberQ[apply["resolvedTerm"]["constants"], "And.intro"] && Sort[apply["resolvedTerm"]["metavariables"]] === Sort[Lookup[apply["goalsAfter"], "id"]]
                ,
                exact["resolvedTerm"]["binders"] === Lookup[Select[First[exact["goalsBefore"]]["locals"], #["name"] === "h"&], "id"]
                ,
                MatchQ[expression, Wolfram`LeanLink`Private`LeanShared[_List]]
                ,
                forward["rewriteRule"]["reverse"] === False && forward["rewriteRule"]["lemmaSource"] === "Nat.zero_add" && forward["rewriteRule"]["equality"]["constants"] === {"Nat.zero_add"}
                ,
                reverse["rewriteRule"]["reverse"] === True
                && reverse["rewriteRule"]["lemmaSource"] === "Nat.zero_add n"
                && reverse["rewriteRule"]["equality"]["constants"] === {"Nat.zero_add"}
                && MemberQ[reverse["resolvedTerm"]["constants"], "Eq.symm"]
                && MatchQ[equality, Wolfram`LeanLink`Private`LeanShared[_List]]
                ,
                atHypothesis["rewriteRule"]["equality"] === Null && MemberQ[atHypothesis["resolvedTerm"]["constants"], "Nat.zero_add"]
                ,
                apply["commandSpan"]["startByte"] < apply["span"]["startByte"]
                ,
                FailureQ[invalidResult] && ! FileExistsQ[invalid]
            }
            ,
            DeleteDirectory[directory, DeleteContents -> True]
        ]
    ]
    ,
    {True, True, True, True, True, True, True, True, True, True, True}
    ,
    TestID -> "LeanTacticTrace-source-spans-and-resolved-goal-references"
]

VerificationTest[
    Block[{directory = CreateDirectory[], file, output, source, trace, rows, goal, local, closed, conditional, proof, sideConditionID, localBefore, localAfter, saved},
        WithCleanup[
            file = FileNameJoin[{directory, "SimpFixture.lean"}];
            output = FileNameJoin[{directory, "trace.ndjson"}];
            source = StringRiffle[
                {
                    "theorem simpGoal (n : Nat) (h : n = 1) : 0 + n = 1 := by",
                    "  simp only [Nat.zero_add]",
                    "  exact h",
                    "theorem simpLocal (n : Nat) (h : 0 + n = 1) : n = 1 := by",
                    "  let saved := n",
                    "  simp only [Nat.zero_add] at h",
                    "  exact h",
                    "theorem simpDischarge (n : Nat) (h : n = 0) : (if n = 0 then 7 else 9) = 7 := by",
                    "  simp (disch := assumption) only [if_pos]",
                    ""
                }
                ,
                "\n"
            ];
            Export[file, source, "Text", CharacterEncoding -> "UTF-8"];
            trace = LeanTacticTrace[File[file], "SimpFixture", File[output]];
            If[trace =!= File[output], Return[trace, Block]];
            rows = ImportByteArray[ByteArray[ToCharacterCode[#, "UTF-8"]], "RawJSON"]& /@ Import[output, "Lines", CharacterEncoding -> "UTF-8"];
            rows = Select[rows, Lookup[#, "syntaxKind"] === "Lean.Parser.Tactic.simp"&];
            goal = SelectFirst[rows, #["theorem"] === "simpGoal"&];
            local = SelectFirst[rows, #["theorem"] === "simpLocal"&];
            closed = SelectFirst[rows, #["theorem"] === "simpDischarge"&];
            conditional = SelectFirst[closed["simpEvidence"]["leaves"], First[#["constants"]] === "if_pos"&];
            proof = BinaryDeserialize[ByteArray[FromDigits[#, 16]& /@ StringCases[conditional["wxfHex"], Repeated[HexadecimalCharacter, {2}]]]];
            sideConditionID = SelectFirst[First[closed["goalsBefore"]]["locals"], #["name"] === "h"&]["id"];
            localBefore = First[local["goalsBefore"]];
            localAfter = First[local["goalsAfter"]];
            saved = SelectFirst[localBefore["locals"], #["name"] === "saved"&];
            {
                goal["simpEvidence"]["transport"] === "Eq.mpr" && goal["simpEvidence"]["continuation"] === First[goal["goalsAfter"]]["id"]
                ,
                local["simpEvidence"]["transport"] === "Eq.mp" && local["simpEvidence"]["continuation"] === First[local["goalsAfter"]]["id"]
                ,
                closed["simpEvidence"]["transport"] === "of_eq_true" && closed["simpEvidence"]["continuation"] === Null && closed["goalsAfter"] === {}
                ,
                conditional["proofArguments"] === {2} && MatchQ[proof, Wolfram`LeanLink`Private`LeanShared[_List]] && Wolfram`LeanLink`Private`sharedExpression[proof][[1, 1, 1, 2]] === LeanFVar[sideConditionID]
                ,
                StringStartsQ[localBefore["targetWXFHex"], "383a"]
                && localBefore["targetWXFHex"] === localAfter["targetWXFHex"]
                && SelectFirst[localBefore["locals"], #["name"] === "h"&]["typeWXFHex"] =!= SelectFirst[localAfter["locals"], #["name"] === "h"&]["typeWXFHex"]
                && StringStartsQ[saved["valueWXFHex"], "383a"]
            }
            ,
            DeleteDirectory[directory, DeleteContents -> True]
        ]
    ]
    ,
    {True, True, True, True, True}
    ,
    TestID -> "LeanTacticTrace-simp-transports-and-conditional-proof-argument"
]

VerificationTest[
    Block[{directory = CreateDirectory[], file, output, source, trace, rows, open, inline, split, successor, target},
        WithCleanup[
            file = FileNameJoin[{directory, "BranchFixture.lean"}];
            output = FileNameJoin[{directory, "trace.ndjson"}];
            source = StringRiffle[
                {
                    "theorem inductionOpen (n : Nat) : 0 + n = n := by",
                    "  induction n",
                    "  case zero => rfl",
                    "  case succ n ih => exact congrArg Nat.succ ih",
                    "theorem inductionInline (n : Nat) : 0 + n = n := by",
                    "  induction n with",
                    "  | succ n ih => exact congrArg Nat.succ ih",
                    "  | zero => rfl",
                    "theorem disjunctionCases (p q : Prop) (h : p \\/ q) : q \\/ p := by",
                    "  cases h with",
                    "  | inl hp => exact Or.inr hp",
                    "  | inr hq => exact Or.inl hq",
                    ""
                }
                ,
                "\n"
            ];
            Export[file, source, "Text", CharacterEncoding -> "UTF-8"];
            trace = LeanTacticTrace[File[file], "BranchFixture", File[output]];
            If[trace =!= File[output], Return[trace, Block]];
            rows = ImportByteArray[ByteArray[ToCharacterCode[#, "UTF-8"]], "RawJSON"]& /@ Import[output, "Lines", CharacterEncoding -> "UTF-8"];
            rows = Select[rows, AssociationQ[Lookup[#, "elimination"]]&];
            open = SelectFirst[rows, #["theorem"] === "inductionOpen"&];
            inline = SelectFirst[rows, #["theorem"] === "inductionInline"&];
            split = SelectFirst[rows, #["theorem"] === "disjunctionCases"&];
            successor = First[inline["elimination"]["branches"]];
            target = BinaryDeserialize[ByteArray[FromDigits[#, 16]& /@ StringCases[successor["targetWXFHex"], Repeated[HexadecimalCharacter, {2}]]]];
            {
                Lookup[open["elimination"]["branches"], "id"] === Lookup[open["goalsAfter"], "id"],
                inline["goalsAfter"] === {} && Lookup[inline["elimination"]["branches"], "tag"] === {"succ", "zero"},
                MatchQ[target, Wolfram`LeanLink`Private`LeanShared[_List]] && Take[Lookup[successor["locals"], "name"], -2] === {"n", "ih"},
                MemberQ[inline["resolvedTerm"]["constants"], "Nat.recAux"] && FreeQ[inline["resolvedTerm"]["constants"], "congrArg"],
                AllTrue[rows, Union[Flatten[Lookup[#["elimination"]["metavariableLinks"], "goals"]]] === Union[Lookup[#["elimination"]["branches"], "id"]]&],
                Lookup[split["elimination"]["branches"], "tag"] === {"inl", "inr"} && AnyTrue[Lookup[split["elimination"]["metavariableLinks"], "goals"], Length[#] === 2&]
            }
            ,
            DeleteDirectory[directory, DeleteContents -> True]
        ]
    ]
    ,
    {True, True, True, True, True, True}
    ,
    TestID -> "LeanTacticTrace-elimination-branches-and-delayed-goal-links"
]

(* The native frontend must finish each command's asynchronous diagnostics
   and then release them. A warning followed by many small commands used to
   make the linter revisit the same messages exponentially many times. *)
VerificationTest[
    Block[{directory = CreateDirectory[], file, output, text, trace, rows},
        WithCleanup[
            file = FileNameJoin[{directory, "Many.lean"}];
            output = FileNameJoin[{directory, "many.ndjson"}];
            text = StringRiffle[Prepend[Table["theorem example" <> ToString[i] <> " : True := by trivial", {i, 80}], "theorem before (unused : Nat) : True := by trivial"], "\n"];
            Export[file, text, "Text", CharacterEncoding -> "UTF-8"];
            trace = LeanTacticTrace[File[file], "Many", File[output], "Theorems" -> {"before", "example80"}];
            rows = ImportByteArray[ByteArray[ToCharacterCode[#, "UTF-8"]], "RawJSON"]& /@ Import[output, "Lines", CharacterEncoding -> "UTF-8"];
            {trace === File[output], First[rows]["version"], Last[rows]["proofs"], Lookup[rows[[2 ;; -2]], "name"], AllTrue[rows[[2 ;; -2]], MatchQ[#["steps"], {__Association}]&]}
            ,
            DeleteDirectory[directory, DeleteContents -> True]
        ]
    ]
    ,
    {True, 2, 2, {"before", "example80"}, True}
    ,
    TestID -> "LeanTacticTrace-streams-long-files-with-per-command-diagnostics"
]

VerificationTest[
    Block[{directory = CreateDirectory[], file, output},
        WithCleanup[
            file = FileNameJoin[{directory, "Later.lean"}];
            output = FileNameJoin[{directory, "later.ndjson"}];
            Table[
                Export[file, "theorem ok : True := by trivial\n" <> invalid, "Text", CharacterEncoding -> "UTF-8"];
                {MatchQ[LeanTacticTrace[File[file], "Later", File[output], "Theorems" -> "ok"], Failure["LeanTacticTraceFailed", _]], ! FileExistsQ[output]}
                ,
                {invalid, {"theorem := by trivial", "theorem bad : False := by exact True.intro"}}
            ]
            ,
            DeleteDirectory[directory, DeleteContents -> True]
        ]
    ]
    ,
    {{True, True}, {True, True}}
    ,
    TestID -> "LeanTacticTrace-rejects-later-parse-and-async-proof-errors-with-no-partial-file"
]

Needs["WolframInstitute`TypeTheory`"]

VerificationTest[
    Block[{source, lean, result, trace, proof, saved, annotation, bad, changed, steps},
        source = "-- \[ForAll] \[DoubleStruckCapitalN]\n" <> "theorem \[Gamma] (a : Nat) : 0 + a = a := by\n" <> "  induction a with\n" <> "  | succ k ih => exact congrArg Nat.succ ih\n" <> "  | zero => rfl";
        lean = LeanImportString[source];
        result = WithCleanup[LeanTacticReplay[lean, "\[Gamma]"], LeanFreeEnvironment[lean]];
        If[! AssociationQ[result], Return[result, Block]];
        trace = LeanTacticTrace[result["Environment"], "\[Gamma]"];
        proof = LeanTacticTrace[result["Proof"]];
        annotation = result["Annotation"]["LeanLink"];
        saved = With[{script = result["Tactics"]},
            HoldComplete[script]
        ];
        steps = annotation["Steps"];
        bad = ReplacePart[steps, {1, Key["TacticIndex"]} -> 0];
        changed = ReplacePart[steps, {1, Key["Source"]} -> "admit"];
        TrueQ[
            trace["ActionNames"] === Cases[result["Tactics"], TypeTheoryTactic[name_String, ___] :> name]
            && trace["Steps"] === steps
            && trace["Source"] === result["Source"]
            && StringStartsQ[trace["Source"], "theorem \[Gamma]"]
            && proof["ActionNames"] === trace["ActionNames"]
            && If[trace["Method"] === "Refine", proof["Steps"] === steps, proof["Method"] === "TypeTheory"]
            && MatchQ[LeanTacticTrace[result["Environment"], "unknown"], Failure["TheoremExpected", _]]
            && AllTrue[
                {bad, changed, Append[steps, First[steps]]},
                Function[links, MatchQ[Wolfram`LeanLink`Private`proofTraceData[saved, Append[annotation, "Steps" -> links]], Failure["TacticMetadata", _]]]
            ]
        ]
    ]
    ,
    True
    ,
    TestID -> "Read-source-and-action-links-after-freeing-Lean-and-reject-stale-spans-and-indices"
]

VerificationTest[
    Block[{counter = 0, info},
        info = Wolfram`LeanLink`Private`proofTraceData[HoldComplete[{TypeTheoryTactic["Exact", ++counter], TypeTheoryTactic["Refine", ++counter, {}, "Origin" -> "not a LeanLink record"], TypeTheoryTactic[Automatic]}]];
        {counter, info["Method"], info["ActionNames"], info["Commands"]}
    ]
    ,
    {0, "TypeTheory", {"Exact", "Refine", Automatic}, {}}
    ,
    TestID -> "Recorded-actions-keep-arguments-held-and-leave-unrelated-origins-alone"
]

If[ MemberQ[TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n == n]]["Properties"], "CoreGoals"],
    VerificationTest[
        Block[{goal, p, q, solved, trace, file = FileNameJoin[{CreateDirectory[], "steps.tte"}], opened, script},
            WithCleanup[
                goal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n]];
                p = LeanTactic[{"intro a", "induction a"}][goal];
                q = TypeTheoryTactic["Reflexivity"][p];
                solved = LeanTactic["rename_i k ih; exact congrArg Nat.succ ih"][q];
                trace = LeanTacticTrace[solved];
                Export[file, TypeTheoryEnvironment[solved["Environment"], {TypeTheoryTheorem["mixed", solved]}]];
                opened = TypeTheoryEnvironment[File[file], "Check" -> True];
                script = LeanTacticTrace[opened, "mixed"];
                script === trace
                && trace["Method"] === "Interactive"
                && MemberQ[trace["ActionNames"], "Reflexivity"]
                && Lookup[trace["Commands"], "Source"] === {"intro a", "induction a", "rename_i k ih; exact congrArg Nat.succ ih"}
                ,
                DeleteDirectory[DirectoryName[file], DeleteContents -> True]
            ]
        ]
        ,
        True
        ,
        TestID -> "Read-the-authored-commands-and-TypeTheory-actions-of-a-mixed-proof-through-a-checked-archive"
    ]
]

EndTestSection[]
