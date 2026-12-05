(* ::Package:: *)

(* Loaded in the TypeTheory bridge's private context. *)

(* Replay the supported syntax against the translated goal and its local context. *)

$leanTacticName = RegularExpression["[A-Za-z_][A-Za-z0-9_']*(?:\\.[A-Za-z_][A-Za-z0-9_']*)*"]

(* A deliberately small term grammar: identifiers, natural literals and
   parenthesized applications. Lean text is never evaluated as WL code. *)
leanTacticTerm[source_String] := Block[{tokens, $tacticTokenPosition = 1, term},
    tokens = StringCases[source, "(" | ")" | (Except[WhitespaceCharacter | "(" | ")"]..)];
    term = readLeanTacticApplication[tokens];
    If[$tacticTokenPosition === Length[tokens] + 1, term, $Failed]
]

readLeanTacticApplication[tokens_List] := Block[{head, arguments = {}, term},
    head = readLeanTacticAtom[tokens];
    If[head === $Failed, Return[$Failed, Block]];
    While[$tacticTokenPosition <= Length[tokens] && tokens[[$tacticTokenPosition]] =!= ")",
        term = readLeanTacticAtom[tokens];
        If[term === $Failed, Return[$Failed, Block]];
        AppendTo[arguments, term]
    ];
    Which[
        arguments === {},
            head
        ,
        StringQ[head],
            Apply[head, arguments]
        ,
        True,
            $Failed
    ]
]

readLeanTacticAtom[tokens_List] := Block[{token, term},
    If[$tacticTokenPosition > Length[tokens], Return[$Failed, Block]];
    token = tokens[[$tacticTokenPosition++]];
    Which[
        StringMatchQ[token, $leanTacticName],
            token
        ,
        StringMatchQ[token, DigitCharacter..],
            FromDigits[token]
        ,
        token === "(",
            term = readLeanTacticApplication[tokens];
            If[term === $Failed || $tacticTokenPosition > Length[tokens] || tokens[[$tacticTokenPosition]] =!= ")", Return[$Failed, Block]];
            $tacticTokenPosition++;
            term
        ,
        True,
            $Failed
    ]
]

translateLeanTactic[line_String] := Block[{words = StringSplit[line, Whitespace, 2], action, argument, names, term},
    If[words === {}, Return[$Failed, Block]];
    action = First[words];
    argument = Last[Rest[words], ""];
    Switch[ action,
        "intro",
            names = StringSplit[argument];
            If[AllTrue[names, StringMatchQ[#, $leanTacticName]&], TypeTheoryTactic @@ Prepend[names, "Introduce"], $Failed]
        ,
        "exact" | "apply",
            term = leanTacticTerm[argument];
            If[ term === $Failed,
                $Failed
                ,
                With[{head = If[action === "exact", "Exact", "Apply"], parsed = term},
                    TypeTheoryTactic[head, parsed]
                ]
            ]
        ,
        "assumption",
            If[argument === "", TypeTheoryTactic["Assumption"], $Failed]
        ,
        "rfl",
            If[argument === "", TypeTheoryTactic["Reflexivity"], $Failed]
        ,
        _,
            $Failed
    ]
]

LeanTacticsToTypeTheory[LeanTactic[steps : {___String}], proof_TypeTheoryProof] := LeanTacticsToTypeTheory[steps, proof]

LeanTacticsToTypeTheory[source_String, proof_TypeTheoryProof] := LeanTacticsToTypeTheory[StringSplit[source, {"\r\n", "\n", "\r"}], proof]

LeanTacticsToTypeTheory[File[path_String], {first_Integer, last_Integer}, proof_TypeTheoryProof] := Block[{source, lines},
    source = Quiet @ Import[path, "Text"];
    If[! StringQ[source], Return[Failure["LeanTacticSource", <|"File" -> path|>], Block]];
    lines = StringSplit[source, {"\r\n", "\n", "\r"}, All];
    If[! (1 <= first <= last <= Length[lines]), Return[Failure["LeanTacticSourceRange", <|"File" -> path, "Range" -> {first, last}|>], Block]];
    LeanTacticsToTypeTheory[Take[lines, {first, last}], proof]
]

LeanTacticsToTypeTheory[steps : {___String}, proof_TypeTheoryProof] := Block[{lines, tactics, state = proof, verdict},
    lines = DeleteCases[StringTrim /@ steps, ""];
    If[First[lines, None] === "by", lines = Rest[lines]];
    tactics = translateLeanTactic /@ lines;
    verdict = FirstPosition[tactics, $Failed, None, {1}, Heads -> False];
    If[verdict =!= None, Return[Failure["UnsupportedLeanTactic", <|"Step" -> First[verdict], "Source" -> Extract[lines, verdict]|>], Block]];
    Do[
        state = tactics[[i]][state];
        If[! MatchQ[state, _TypeTheoryProof], Return[Failure["LeanTacticReplay", <|"Step" -> i, "Source" -> lines[[i]], "Cause" -> state|>], Block]]
        ,
        {i, Length[tactics]}
    ];
    If[state["Goals"] === {}, tactics, Failure["LeanTacticIncomplete", <|"Goals" -> state["Goals"]|>]]
]

(* Only the outer assignment of a theorem establishes an authored by proof. *)
authoredByBody[source_String] := Block[{depth = 0, comment = 0, quote = None, theorem = False, token, body},
    Do[
        token = StringTake[source, span];
        Which[
            comment > 0,
                Switch[ token,
                    "/-",
                        comment++
                    ,
                    "-/",
                        comment--
                ]
            ,
            quote =!= None,
                If[token === quote, quote = None]
            ,
            token === "/-",
                comment = 1
            ,
            token === "--",
                quote = "\n"
            ,
            token === "\"",
                quote = "\""
            ,
            token === "«",
                quote = "»"
            ,
            MemberQ[{"(", "[", "{"}, token],
                depth++
            ,
            MemberQ[{")", "]", "}"}, token],
                depth--
            ,
            depth === 0 && MemberQ[{"theorem", "lemma"}, token],
                theorem = True
            ,
            depth === 0 && MemberQ[{"|", "=>"}, token],
                Return[None, Block]
            ,
            depth === 0 && token === ":=",
                body = StringTrim[StringDrop[source, Last[span]]];
                Return[If[theorem && StringMatchQ[body, "by" ~~ Whitespace ~~ ___], StringDrop[body, 2], None], Block]
        ]
        ,
        {span, StringPosition[source, RegularExpression["/-|-/|--|\\\\.|\"|«|»|\\n|:=|=>|[()\\[\\]{}|]|\\b(?:theorem|lemma)\\b"], Overlaps -> False]}
    ];
    None
]

LeanTacticsToTypeTheory[term_LeanTerm, proof_TypeTheoryProof] := Block[{source = term["Source"], body},
    If[! StringQ[source], Return[evaluationFailure["LeanTacticSource", "The declaration's Lean source is unavailable.", <|"Name" -> term["Name"]|>], Block]];
    body = authoredByBody[StringReplace[source, {"\r\n" -> "\n", "\r" -> "\n"}]];
    If[body === None, Return[evaluationFailure["LeanTacticSource", "The declaration has no single outer by proof.", <|"Name" -> term["Name"]|>], Block]];
    LeanTacticsToTypeTheory[body, proof]
]

(* Tactic arguments use Lean's elaborator, so their applications omit @. *)
recordedLeanTactics[HoldComplete[options___]] := Replace[
    FirstCase[HoldComplete[options], ("Tactics" -> steps_) :> HoldComplete[steps], HoldComplete[{}]]
    ,
    {
        HoldComplete[tactics : {___TypeTheoryTactic}] :> tactics,
        HoldComplete[None] :> {},
        _ :> bridgeFailure["InvalidRecordedTactics", "The theorem's Tactics option does not contain a list of TypeTheory tactics.", {}]
    }
]

tacticArguments[arguments_HoldComplete] := List @@ Map[HoldComplete, arguments]

tacticProofData[TypeTheoryProof[data_Association]] := data

replayExportTactic[state_, tactic_] := With[{next = tactic[state]},
    If[! MatchQ[next, TypeTheoryProof[_Association]], bridgeFailure["TacticExportReplay", "The recorded tactic `1` did not replay in TypeTheory.", {tactic}]];
    next
]

tacticReferenceText[key_HoldComplete, scope_Association] := With[{name = Lookup[scope, key, leanName[key]]},
    If[! StringMatchQ[name, $leanTacticName], bridgeFailure["UnsupportedTacticArgument", "The tactic name `1` cannot be written as a simple Lean name.", {HoldForm @@ key}]];
    name
]

tacticTermText[key : HoldComplete[_Symbol | _String], scope_Association] := tacticReferenceText[key, scope]

tacticTermText[HoldComplete[n_Integer], _Association] /; n >= 0 := IntegerString[n]

tacticTermText[HoldComplete[(head : _Symbol | _String)[arguments__]], scope_Association] := "(" <> StringRiffle[Prepend[tacticTermText[#, scope]& /@ tacticArguments[HoldComplete[arguments]], tacticReferenceText[HoldComplete[head], scope]], " "] <> ")"

tacticTermText[key_HoldComplete, _Association] := bridgeFailure["UnsupportedTacticArgument", "The tactic term `1` cannot be written as Lean source.", {HoldForm @@ key}]

introductionScope[arguments_HoldComplete, scope_Association] := Block[{extended = scope, identifiers = {}, identifier},
    Scan[
        Function[key,
            If[! MatchQ[key, HoldComplete[_Symbol | _String]], bridgeFailure["UnsupportedTacticArgument", "Lean intro expects a name, not `1`.", {HoldForm @@ key}]];
            identifier = freshIdentifier[key, extended];
            AppendTo[identifiers, identifier];
            AssociateTo[extended, key -> identifier]
        ]
        ,
        tacticArguments[arguments]
    ];
    {identifiers, extended}
]

leanTacticLine[TypeTheoryTactic["Introduce", names__], scope_Association] := With[{intro = introductionScope[HoldComplete[names], scope]},
    {"intro " <> StringRiffle[First[intro], " "], Last[intro]}
]

leanTacticLine[TypeTheoryTactic["Assumption"], scope_Association] := {"assumption", scope}

leanTacticLine[TypeTheoryTactic["Reflexivity"], scope_Association] := {"rfl", scope}

leanTacticLine[TypeTheoryTactic[action : "Apply" | "Exact", term_], scope_Association] := {ToLowerCase[action] <> " " <> tacticTermText[HoldComplete[term], scope], scope}

leanTacticLine[tactic_, _Association] := bridgeFailure["UnsupportedTypeTheoryTactic", "The recorded tactic `1` has no supported Lean translation.", {tactic}]

linearLeanTactics[tactics_List, scope_Association] := Block[{lines = {}, current = scope, line},
    Do[
        {line, current} = leanTacticLine[tactic, current];
        AppendTo[lines, line]
        ,
        {tactic, tactics}
    ];
    {lines, current}
]

inductionTarget[TypeTheoryTactic["Induction", name : _Symbol | _String], scope_Association] := With[{target = Lookup[scope, HoldComplete[name], None]},
    If[target === None, bridgeFailure["UnsupportedTypeTheoryTactic", "Induction needs a local hypothesis introduced by the recorded proof.", {}]];
    target
]

inductionTarget[_, _Association] := bridgeFailure["UnsupportedTypeTheoryTactic", "Lean tactic export supports induction on a local name.", {}]

(* TypeTheory leaves the predecessor and induction hypothesis as goal binders.
   Lean introduces them when entering the successor case. *)
renderNatInduction[tactics_List, states_List, scope_Association] := Block[{target = inductionTarget[First[tactics], scope], caseState = tacticProofData[states[[2]]], goals, cases, successor, zeroLines, stepLines, binders, successorTactics},
    goals = caseState["Goals"];
    cases = Function[id, caseState["Metavariables"][id]["Case"]] /@ goals;
    If[ Length[tacticProofData[First[states]]["Goals"]] =!= 1 || ! MatchQ[cases, {_HoldComplete, _HoldComplete}] || (leanName /@ cases) =!= {"Nat.zero", "Nat.succ"},
        bridgeFailure["UnsupportedTypeTheoryTactic", "Lean tactic export supports one induction on Nat with no other open goals.", {}]
    ];
    successor = FirstPosition[Function[state, First[tacticProofData[state]["Goals"], None]] /@ states, Last[goals], None];
    If[successor === None, bridgeFailure["UnsupportedTypeTheoryTactic", "The recorded proof does not enter the Nat successor case separately.", {}]];
    successor = First[successor];
    zeroLines = First[linearLeanTactics[tactics[[2 ;; successor - 1]], scope]];
    successorTactics = Drop[tactics, successor - 1];
    {binders, stepLines} = Replace[
        successorTactics
        ,
        {
            {TypeTheoryTactic["Introduce", predecessor_, hypothesis_], remaining___} :> With[{intro = introductionScope[HoldComplete[predecessor, hypothesis], scope]},
                {First[intro], First[linearLeanTactics[{remaining}, Last[intro]]]}
            ]
            ,
            _ :> bridgeFailure["UnsupportedTypeTheoryTactic", "Introduce the predecessor and induction hypothesis together at the start of the Nat successor case.", {}]
        }
    ];
    Join[{"  induction " <> target, "  case zero =>"}, ("    " <> #&) /@ zeroLines, {"  case succ " <> StringRiffle[binders, " "] <> " =>"}, ("    " <> #&) /@ stepLines]
]

supportedExportTacticQ[tactic_] := MatchQ[
    tactic,
    TypeTheoryTactic["Introduce", (_Symbol | _String)..] | TypeTheoryTactic["Assumption" | "Reflexivity"] | TypeTheoryTactic["Apply" | "Exact", _] | TypeTheoryTactic["Induction", _Symbol | _String]
]

renderLeanTactics[HoldComplete[statement_], tactics_List] := Block[{initial, states, induction, prefix, lines},
    Scan[Function[tactic, If[! supportedExportTacticQ[tactic], bridgeFailure["UnsupportedTypeTheoryTactic", "The recorded tactic `1` has no supported Lean translation.", {tactic}]]], tactics];
    initial = TypeTheoryProof[statement, $environment];
    If[! MatchQ[initial, TypeTheoryProof[_Association]], bridgeFailure["TacticExportReplay", "Could not start a TypeTheory proof of the exported statement.", {}]];
    states = FoldList[replayExportTactic, initial, tactics];
    If[tacticProofData[Last[states]]["Goals"] =!= {}, bridgeFailure["TacticExportReplay", "The recorded TypeTheory tactics leave open goals.", {}]];
    induction = Position[tactics, TypeTheoryTactic["Induction", ___], {1}, Heads -> False];
    lines = Switch[ induction,
        {},
            ("  " <> #&) /@ First[linearLeanTactics[tactics, <||>]]
        ,
        {{_Integer}},
            With[{position = First[First[induction]]},
                prefix = linearLeanTactics[Take[tactics, position - 1], <||>];
                Join[("  " <> #&) /@ First[prefix], renderNatInduction[Drop[tactics, position - 1], Drop[states, position - 1], Last[prefix]]]
            ]
        ,
        _,
            bridgeFailure["UnsupportedTypeTheoryTactic", "Lean tactic export supports one induction per theorem.", {}]
    ];
    StringRiffle[lines, "\n"]
]

verifyTacticExport[source_String, environment_, theorems_List] := Block[{checked},
    checked = If[environment === None, LeanImportString[source], LeanImportString[environment, source]];
    If[! MatchQ[checked, _LeanEnvironment], bridgeFailure["LeanTacticExportCheck", "Lean did not accept the generated source.", {}]];
    WithCleanup[
        Scan[
            Function[key,
                With[{name = leanName[key]},
                    If[checked[name]["Kind"] =!= "theorem", bridgeFailure["LeanTacticExportCheck", "The generated module does not contain theorem `1`.", {name}]];
                    With[{axioms = checked[name]["Axioms"]},
                        If[! MatchQ[axioms, {___String}] || MemberQ[axioms, "sorryAx"], bridgeFailure["LeanTacticExportCheck", "Could not verify an admission-free Lean proof of `1`.", {name}]]
                    ]
                ]
            ]
            ,
            theorems
        ]
        ,
        LeanFreeEnvironment[checked]
    ]
]
