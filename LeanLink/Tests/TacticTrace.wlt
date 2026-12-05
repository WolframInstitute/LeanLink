BeginTestSection["TacticTrace"]

VerificationTest[
    Block[{directory = CreateDirectory[], file, output, invalid, source, trace, rows, apply, exact, rewrite, bytes, expression, invalidResult},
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
            rewrite = SelectFirst[rows, AssociationQ[Lookup[#, "rewriteRule"]]&];
            bytes = ToCharacterCode[source, "UTF-8"];
            expression = BinaryDeserialize[ByteArray[FromDigits[#, 16]& /@ StringCases[exact["resolvedTerm"]["wxfHex"], Repeated[HexadecimalCharacter, {2}]]]];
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
                rewrite["rewriteRule"]["lemmaSource"] === "Nat.zero_add" && MemberQ[rewrite["resolvedTerm"]["constants"], "Nat.zero_add"]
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
    {True, True, True, True, True, True, True, True, True}
    ,
    TestID -> "LeanTacticTrace-source-spans-and-resolved-goal-references"
]

EndTestSection[]
