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
    Block[{directory = CreateDirectory[], file, output, source, trace, rows, goal, local, closed, conditional, proof, sideConditionID},
        WithCleanup[
            file = FileNameJoin[{directory, "SimpFixture.lean"}];
            output = FileNameJoin[{directory, "trace.ndjson"}];
            source = StringRiffle[
                {
                    "theorem simpGoal (n : Nat) (h : n = 1) : 0 + n = 1 := by",
                    "  simp only [Nat.zero_add]",
                    "  exact h",
                    "theorem simpLocal (n : Nat) (h : 0 + n = 1) : n = 1 := by",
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
            {
                goal["simpEvidence"]["transport"] === "Eq.mpr" && goal["simpEvidence"]["continuation"] === First[goal["goalsAfter"]]["id"],
                local["simpEvidence"]["transport"] === "Eq.mp" && local["simpEvidence"]["continuation"] === First[local["goalsAfter"]]["id"],
                closed["simpEvidence"]["transport"] === "of_eq_true" && closed["simpEvidence"]["continuation"] === Null && closed["goalsAfter"] === {},
                conditional["proofArguments"] === {2} && MatchQ[proof, Wolfram`LeanLink`Private`LeanShared[_List]] && Wolfram`LeanLink`Private`sharedExpression[proof][[1, 1, 1, 2]] === LeanFVar[sideConditionID]
            }
            ,
            DeleteDirectory[directory, DeleteContents -> True]
        ]
    ]
    ,
    {True, True, True, True}
    ,
    TestID -> "LeanTacticTrace-simp-transports-and-conditional-proof-argument"
]

EndTestSection[]
