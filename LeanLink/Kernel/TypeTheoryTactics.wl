(* ::Package:: *)

(* Loaded in the TypeTheory bridge's private context. *)

(* Replay the supported syntax against the translated goal and its local context. *)

$leanTacticName = RegularExpression["[A-Za-z_][A-Za-z0-9_']*(?:\\.[A-Za-z_][A-Za-z0-9_']*)*"]

(* Use the prelude's registered comparisons on natural numbers. The
   primitive reductions matter for large closed bounds, for example
   when Lean checks a character literal in an arithmetic certificate. *)
$tacticPreludeNames = <|HoldComplete["equalityCongruence"] -> "congrArg", HoldComplete["equal"] -> "Nat.beq", HoldComplete["lessEqual"] -> "Nat.ble"|>

(* A proof in a Lean-derived environment already uses the Lean spelling. Only
   translate a missing name to the corresponding constant of the prelude. *)
importTacticNames[environment_TypeTheoryEnvironment] := Block[{prelude = TypeTheoryEnvironment["Prelude"], names},
    names = Cases[Normal[Join[$preludeLeanNames, $tacticPreludeNames]], (HoldComplete[name_String] -> lean_String) :> (lean -> name)];
    Association @ Select[names, Function[rule, ! KeyExistsQ[environment, First[rule]] && KeyExistsQ[environment, Last[rule]] && environment[Last[rule]] === prelude[Last[rule]]]]
]

localTacticNames[TypeTheoryProof[data_Association]] := If[data["Goals"] === {}, {}, Cases[Values[data["Metavariables"][First[data["Goals"]]]["Context"]], entry_Association :> entry["Name"]] /. HoldComplete[name_String] :> name]

$tacticNames = <||>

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
            Lookup[$tacticNames, token, token]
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
        "constructor" | "decide",
            If[argument === "", TypeTheoryTactic @@ {Capitalize[action]}, $Failed]
        ,
        "use",
            names = leanTacticTerm /@ (StringTrim /@ StringSplit[argument, ",", All]);
            If[names === {} || MemberQ[names, $Failed], $Failed, TypeTheoryTactic @@ Prepend[names, "Witness"]]
        ,
        _,
            $Failed
    ]
]

LeanTacticsToTypeTheory[LeanTactic[steps : {___String}], proof_TypeTheoryProof] := LeanTacticsToTypeTheory[steps, proof]

LeanTacticsToTypeTheory[source_String, proof_TypeTheoryProof] := LeanTacticsToTypeTheory[StringSplit[source, {"\r\n", "\n", "\r"}], proof]

LeanTacticsToTypeTheory[File[path_String], {first_Integer, last_Integer}, proof_TypeTheoryProof] := Block[{source, lines},
    source = Quiet @ Import[path, "Text", CharacterEncoding -> "UTF-8"];
    If[! StringQ[source], Return[Failure["LeanTacticSource", <|"File" -> path|>], Block]];
    lines = StringSplit[source, {"\r\n", "\n", "\r"}, All];
    If[! (1 <= first <= last <= Length[lines]), Return[Failure["LeanTacticSourceRange", <|"File" -> path, "Range" -> {first, last}|>], Block]];
    LeanTacticsToTypeTheory[Take[lines, {first, last}], proof]
]

unsupportedLeanTactic[i_, line_] := Throw[Failure["UnsupportedLeanTactic", <|"Step" -> i, "Source" -> line|>], $bridgeTag]

replayLeanStep[state_, tactic_, i_, line_] := Block[{next},
    If[tactic === $Failed, unsupportedLeanTactic[i, line]];
    next = tactic[state];
    If[! MatchQ[next, TypeTheoryProof[_Association]], Throw[Failure["LeanTacticReplay", <|"Step" -> i, "Source" -> line, "Cause" -> next|>], $bridgeTag]];
    next
]

(* The cases must agree with the goals opened by induction. Keep the actual
   successor goal ID so that a tactic for zero cannot consume its sibling. *)
natInductionGoalsQ[data_Association] := MemberQ[
    {{HoldComplete["zero"], HoldComplete["successor"]}, {HoldComplete["Nat.zero"], HoldComplete["Nat.succ"]}},
    Function[id, data["Metavariables"][id]["Case"]] /@ data["Goals"]
]

readNatCase[line_String, marker_String, label_String, i_] := Block[{arrow, header, names},
    arrow = StringPosition[line, "=>"];
    If[Length[arrow] =!= 1, unsupportedLeanTactic[i, line]];
    header = StringSplit[StringTake[line, arrow[[1, 1]] - 1]];
    If[Take[header, UpTo[2]] =!= {marker, label}, unsupportedLeanTactic[i, line]];
    names = Drop[header, 2];
    If[Length[names] =!= If[label === "zero", 0, 2] || ! DuplicateFreeQ[names] || ! AllTrue[names, StringMatchQ[#, $leanTacticName]&], unsupportedLeanTactic[i, line]];
    {names, StringTrim[StringDrop[line, arrow[[1, 2]]]]}
]

(* The lightweight source reader can address the two Nat goals by tag.
   The native route also keeps the author's order, spans and dependent
   contexts for arbitrarily nested eliminations. *)
orderNatCases[lines_List] := Block[{positions, tags, start, split},
    positions = Flatten[Position[lines, s_String /; StringMatchQ[s, ("case" | "|") ~~ Whitespace ~~ __], {1}]];
    If[Length[positions] =!= 2, Return[lines, Block]];
    tags = Take[StringSplit[#], UpTo[2]]& /@ lines[[positions]];
    If[! MatchQ[tags, {{marker_, "succ"}, {marker_, "zero"}}], Return[lines, Block]];
    {start, split} = positions;
    If[start === 1 || ! StringStartsQ[lines[[start - 1]], "induction "], Return[lines, Block]];
    Join[Take[lines, start - 1], Drop[lines, split - 1], Take[lines, {start, split - 1}]]
]

sourceRewrite[rule_, at_] := Block[{reverse, term, direction},
    reverse = StringStartsQ[rule, "\[LeftArrow]" | "<-"];
    term = leanTacticTerm[StringTrim[StringReplace[rule, StartOfString ~~ ("\[LeftArrow]" | "<-") -> ""]]];
    If[term === $Failed, Return[$Failed, Block]];
    direction = If[reverse, "RightToLeft", "LeftToRight"];
    TypeTheoryTactic @@ Join[{"Rewrite", term, direction}, If[at === None, {}, {"At" -> at}]]
]

sourceRewrites[line_String, i_] := Block[{parts, at, rules},
    parts = StringCases[line, RegularExpression["^(?:rw|rewrite)\\s*\\[([^\\[\\]]+)\\]\\s*(?:at\\s+([A-Za-z_][A-Za-z0-9_']*))?$"] :> {"$1", "$2"}];
    If[Length[parts] =!= 1, unsupportedLeanTactic[i, line]];
    at = Replace[Last[First[parts]], "" -> None];
    rules = StringTrim /@ StringSplit[First[First[parts]], ",", All];
    If[MemberQ[rules, ""], unsupportedLeanTactic[i, line]];
    sourceRewrite[#, at]& /@ rules
]

LeanTacticsToTypeTheory[steps : {___String}, proof_TypeTheoryProof] := catchBridgeFailure @
    Block[{lines, line, words, tactic, tactics = {}, state = proof, aliases = importTacticNames[proof["Environment"]], marker = None, pending = {}, successor = None, data, binders, rewrites, next},
        lines = DeleteCases[StringTrim /@ steps, ""];
        If[lines =!= {} && StringMatchQ[First[lines], "by" ~~ Whitespace ~~ __], lines[[1]] = StringTrim[StringDrop[First[lines], 2]]];
        If[First[lines, None] === "by", lines = Rest[lines]];
        lines = orderNatCases[lines];
        Do[
            line = lines[[i]];
            data = tacticProofData[state];
            If[ pending =!= {} && (First[pending] === "zero" || First[data["Goals"], None] === successor),
                {binders, line} = readNatCase[line, marker, First[pending], i];
                pending = Rest[pending];
                If[ binders =!= {},
                    tactic = TypeTheoryTactic @@ Prepend[binders, "Introduce"];
                    state = replayLeanStep[state, tactic, i, lines[[i]]];
                    AppendTo[tactics, tactic]
                ];
                If[line === "", Continue[]]
            ];
            words = StringSplit[line];
            If[ StringMatchQ[line, ("rw" | "rewrite") ~~ Whitespace... ~~ "[" ~~ __],
                (* Rewrite can itself close a reflexive goal in TypeTheory.
                   Never send a subsequent rule or an implicit rfl to the
                   next branch of an induction or constructor. *)
                If[data["Goals"] === {}, unsupportedLeanTactic[i, line]];
                rewrites = Block[{$tacticNames = KeyDrop[aliases, localTacticNames[state]]},
                    sourceRewrites[line, i]
                ];
                Do[
                    If[tacticProofData[state]["Goals"] === Rest[data["Goals"]] || ! MatchQ[rule, _TypeTheoryTactic], unsupportedLeanTactic[i, line]];
                    state = replayLeanStep[state, rule, i, lines[[i]]]
                    ,
                    {rule, rewrites}
                ];
                tactics = Join[tactics, rewrites];
                If[ StringStartsQ[line, "rw"] && tacticProofData[state]["Goals"] =!= Rest[data["Goals"]] && tacticProofData[state]["Goals"] =!= {},
                    next = TypeTheoryTactic["Reflexivity"][state];
                    If[ MatchQ[next, TypeTheoryProof[_Association]],
                        state = next;
                        tactics = Append[tactics, TypeTheoryTactic["Reflexivity"]]
                    ]
                ];
                Continue[]
            ];
            If[ First[words] === "induction",
                If[ marker =!= None || Length[data["Goals"]] =!= 1 || ! MatchQ[words, {"induction", _String} | {"induction", _String, "with"}] || ! StringMatchQ[words[[2]], $leanTacticName],
                    unsupportedLeanTactic[i, lines[[i]]]
                ];
                marker = If[Length[words] === 3, "|", "case"];
                tactic = With[{name = words[[2]]},
                    TypeTheoryTactic["Induction", name]
                ];
                state = replayLeanStep[state, tactic, i, lines[[i]]];
                data = tacticProofData[state];
                If[! natInductionGoalsQ[data], unsupportedLeanTactic[i, lines[[i]]]];
                pending = {"zero", "succ"};
                successor = Last[data["Goals"]]
                ,
                tactic = Block[{$tacticNames = KeyDrop[aliases, localTacticNames[state]]},
                    translateLeanTactic[line]
                ];
                state = replayLeanStep[state, tactic, i, lines[[i]]]
            ];
            AppendTo[tactics, tactic]
            ,
            {i, Length[lines]}
        ];
        If[pending === {} && state["Goals"] === {}, tactics, Failure["LeanTacticIncomplete", <|"Goals" -> state["Goals"], "Cases" -> pending|>]]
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

(* Asking for tactics on a target never quietly prints its proof term. Auxiliary
   declarations can still be emitted as terms when they have no script. *)
requireTacticProof[key_HoldComplete, needed_List] := If[ ! MemberQ[needed, key] || ! MatchQ[
    $declarationIndex[key],
    TypeTheoryTheorem[_, _, _, options___] /; recordedLeanTactics[HoldComplete[options]] =!= {}
],
    bridgeFailure["MissingRecordedTactics", "The requested declaration `1` has no recorded proof to export as tactics.", {HoldForm @@ key}]
]

tacticReferenceText[key_HoldComplete, scope_Association] := With[{name = Lookup[scope, key, leanName[key]]},
    If[! StringMatchQ[name, $leanTacticName], bridgeFailure["UnsupportedTacticArgument", "The tactic name `1` cannot be written as a simple Lean name.", {HoldForm @@ key}]];
    name
]

tacticTermText[key : HoldComplete[_Symbol | _String], scope_Association] := tacticReferenceText[key, scope]

tacticTermText[HoldComplete[n_Integer], _Association] /; n >= 0 := IntegerString[n]

tacticTermText[HoldComplete[(head : _Symbol | _String)[arguments__]], scope_Association] := "(" <> StringRiffle[Prepend[tacticTermText[#, scope]& /@ tacticArguments[HoldComplete[arguments]], tacticReferenceText[HoldComplete[head], scope]], " "] <> ")"

tacticTermText[key_HoldComplete, _Association] := bridgeFailure["UnsupportedTacticArgument", "The tactic term `1` cannot be written as Lean source.", {HoldForm @@ key}]

introductionScope[arguments_HoldComplete, scope_Association] := Block[{extended = scope, identifiers = CreateDataStructure["DynamicArray"], identifier},
    Scan[
        Function[key,
            If[! MatchQ[key, HoldComplete[_Symbol | _String]], bridgeFailure["UnsupportedTacticArgument", "Lean intro expects a name, not `1`.", {HoldForm @@ key}]];
            identifier = freshIdentifier[key, extended];
            identifiers["Append", identifier];
            AssociateTo[extended, key -> identifier]
        ]
        ,
        tacticArguments[arguments]
    ];
    {Normal[identifiers], extended}
]

leanTacticLine[TypeTheoryTactic["Introduce", names__], scope_Association] := With[{intro = introductionScope[HoldComplete[names], scope]},
    {"intro " <> StringRiffle[First[intro], " "], Last[intro]}
]

leanTacticLine[TypeTheoryTactic["Assumption"], scope_Association] := {"assumption", scope}

leanTacticLine[TypeTheoryTactic["Reflexivity"], scope_Association] := {"rfl", scope}

leanTacticLine[TypeTheoryTactic["Constructor"], scope_Association] := {"constructor", scope}

leanTacticLine[TypeTheoryTactic["Decide"], scope_Association] := {"decide", scope}

leanTacticLine[TypeTheoryTactic["Witness", witnesses__], scope_Association] := {
    "refine \[LeftAngleBracket]" <> StringRiffle[Append[tacticTermText[#, scope]& /@ tacticArguments[HoldComplete[witnesses]], "?_"], ", "] <> "\[RightAngleBracket]",
    scope
}

leanTacticLine[TypeTheoryTactic["Rewrite", term_], scope_Association] := leanTacticLine[TypeTheoryTactic["Rewrite", term, "LeftToRight"], scope]

leanTacticLine[TypeTheoryTactic["Rewrite", term_, "At" -> local_], scope_Association] := leanTacticLine[TypeTheoryTactic["Rewrite", term, "LeftToRight", "At" -> local], scope]

leanTacticLine[TypeTheoryTactic["Rewrite", term_, direction : "LeftToRight" | "RightToLeft", options___Rule], scope_Association] := Block[{location},
    location = Replace[
        HoldComplete[options],
        {
            HoldComplete[] -> "",
            HoldComplete["At" -> local_] :> " at " <> tacticReferenceText[HoldComplete[local], scope],
            _ :> bridgeFailure["UnsupportedTypeTheoryTactic", "Invalid rewrite location.", {}]
        }
    ];
    {"rewrite [" <> If[direction === "RightToLeft", "\[LeftArrow] ", ""] <> tacticTermText[HoldComplete[term], scope] <> "]" <> location, scope}
]

leanTacticLine[TypeTheoryTactic[action : "Apply" | "Exact", term_], scope_Association] := {ToLowerCase[action] <> " " <> tacticTermText[HoldComplete[term], scope], scope}

leanTacticLine[TypeTheoryTactic["Change", statement_], scope_Association] := {"change " <> tacticTermText[HoldComplete[statement], scope], scope}

leanTacticLine[TypeTheoryTactic[action : "Generalize" | "Clear", names__], scope_Association] := Block[{keys = tacticArguments[HoldComplete[names]]},
    If[! AllTrue[keys, KeyExistsQ[scope, #]&], unsupportedBranches[]];
    {If[action === "Generalize", "revert ", "clear "] <> StringRiffle[Lookup[scope, keys], " "], KeyDrop[scope, keys]}
]

leanTacticLine[closingRewrite[tactic_], scope_Association] := With[{line = First[leanTacticLine[tactic, scope]]},
    {StringReplace[line, StartOfString ~~ "rewrite " -> "rw "], scope}
]

leanTacticLine[tactic_, _Association] := bridgeFailure["UnsupportedTypeTheoryTactic", "The recorded tactic `1` has no supported Lean translation.", {tactic}]

(* The proof state supplies the exact ids for an elimination's children.
   A branch ends only when the siblings left on entry are again the open
   goals in their original order. This also handles a case nested inside
   another case or the first goal of a constructor. *)
unsupportedBranches[] := bridgeFailure["UnsupportedTypeTheoryTactic", "The goal order needs explicit assignments.", {}]

branchEnd[states_, start_, stop_, remaining_] := Replace[SelectFirst[Range[start + 1, stop + 1], tacticProofData[states[[#]]]["Goals"] === remaining&, None], None :> unsupportedBranches[]]

binderDomains[WolframInstitute`TypeTheory`PackageScope`dependentFunctionType[_, domain_, body_, _]] := Prepend[binderDomains[body], domain]

binderDomains[_] := {}

(* Cases introduces the constructor fields. Induction adds one hypothesis
   for each recursive field. Parameters do not introduce branch names. *)
branchHeader[data_, id_, action_, script_, start_, end_, scope_] := Block[{key, constructor, fields, count, label, position = start, names = {}, local = scope, intro},
    key = data["Metavariables"][id]["Case"];
    If[! MatchQ[key, HoldComplete[_]], unsupportedBranches[]];
    constructor = WolframInstitute`TypeTheory`PackageScope`constantRecord[data["Environment"], key];
    If[! MatchQ[constructor, KeyValuePattern[{"Kind" -> "Constructor", "NumberOfFields" -> _Integer}]], unsupportedBranches[]];
    label = Last[StringSplit[leanName[key], "."]];
    If[! StringMatchQ[label, $leanTacticName], unsupportedBranches[]];
    count = constructor["NumberOfFields"];
    If[ action === "Induction" && count > 0,
        fields = Drop[binderDomains[constructor["Type"]], constructor["NumberOfParameters"]];
        count += Count[fields, field_ /; WolframInstitute`TypeTheory`PackageScope`conclusionName[field] === constructor["InductiveType"]]
    ];
    While[Length[names] < count && position < end,
        intro = Replace[script[[position]], {TypeTheoryTactic["Introduce", arguments__] :> introductionScope[HoldComplete[arguments], local], _ :> unsupportedBranches[]}];
        names = Join[names, First[intro]];
        local = Last[intro];
        position++
    ];
    If[Length[names] =!= count || position >= end, unsupportedBranches[]];
    {StringRiffle[Join[{"case", label}, names, {"=>"}], " "], local, position}
]

branchCommand[TypeTheoryTactic[mode : "Induction" | "Cases", term_], scope_] := ToLowerCase[mode] <> " " <> tacticTermText[HoldComplete[term], scope]

haveCommand[TypeTheoryTactic["Have", name_, statement_], scope_] := With[{intro = introductionScope[HoldComplete[name], scope]},
    {"have " <> First[First[intro]] <> " : " <> tacticTermText[HoldComplete[statement], scope] <> " := by", Last[intro]}
]

renderBlock[states_, script_, start_, stop_, initial_, indent_] := Block[{i = start, scope = initial, lines = CreateDataStructure["DynamicArray"], item, before, after, tail, goals, count, line, end, pos, nested, branch},
    While[i <= stop,
        item = script[[i]];
        before = tacticProofData[states[[i]]];
        after = tacticProofData[states[[i + 1]]];
        If[ ! MatchQ[item, TypeTheoryTactic["Have" | "Induction" | "Cases", ___]],
            If[MatchQ[item, TypeTheoryTactic["Rewrite", __]] && Rest[before["Goals"]] === after["Goals"], item = closingRewrite[item]];
            {line, scope} = leanTacticLine[item, scope];
            If[line =!= "", lines["Append", indent <> StringReplace[line, "\n" -> "\n" <> indent]]];
            i++;
            Continue[]
        ];
        goals = after["Goals"];
        tail = Rest[before["Goals"]];
        count = Length[goals] - Length[tail];
        If[count < 0 || Drop[goals, count] =!= tail, unsupportedBranches[]];
        i++;
        If[ MatchQ[item, TypeTheoryTactic["Have", __]],
            If[count =!= 2, unsupportedBranches[]];
            end = branchEnd[states, i, stop, Rest[goals]];
            {line, nested} = haveCommand[item, scope];
            lines["Append", indent <> line];
            lines["Append", renderBlock[states, script, i, end - 1, scope, indent <> "  "]];
            i = end;
            scope = nested
            ,
            lines["Append", indent <> branchCommand[item, scope]];
            Do[
                If[tacticProofData[states[[i]]]["Goals"] =!= Drop[goals, branch - 1], unsupportedBranches[]];
                end = branchEnd[states, i, stop, Drop[goals, branch]];
                {line, nested, pos} = branchHeader[after, goals[[branch]], First[item], script, i, end, scope];
                lines["Append", indent <> line];
                lines["Append", renderBlock[states, script, pos, end - 1, nested, indent <> "  "]];
                i = end
                ,
                {branch, count}
            ]
        ]
    ];
    StringRiffle[Normal[lines], "\n"]
]

supportedExportTacticQ[tactic_] := MatchQ[
    tactic
    ,
    TypeTheoryTactic["Introduce" | "Generalize" | "Clear", (_Symbol | _String)..]
    | TypeTheoryTactic["Assumption" | "Reflexivity" | "Constructor" | "Decide"]
    | TypeTheoryTactic["Apply" | "Exact" | "Induction" | "Cases" | "Change", _]
    | TypeTheoryTactic["Have", _Symbol | _String, _]
    | TypeTheoryTactic["Witness" | "Rewrite", __]
]

renderLeanTactics[states_List, script_List] := renderBlock[states, script, 1, Length[script], <||>, "  "]

(* The displayed statement uses notation and inferred instances so the
   user's tactics have the same surface goal. Ask Lean to specialize the
   resulting theorem at its original universe parameters and check that
   against a second rendering from the core type with explicit arguments.
   Keep these checks local to the verifier. *)
tacticTypeCheck[TypeTheoryTheorem[name_, _, _, options___]] := Block[{$universeNames = universeNames[HoldComplete[options]], $assignmentSyntax = True, $rawTacticImport = True, type, header},
    type = WolframInstitute`TypeTheory`PackageScope`constantRecord[$environment, HoldComplete[name]]["Type"];
    header = If[Length[$universeNames] === 0, "", "universe " <> StringRiffle[Values[$universeNames], " "] <> "\n"];
    "\n\nsection\n" <> header <> "example : " <> stepTelescopeText[$environment, type] <> " := @" <> leanName[HoldComplete[name]] <> universeSuffix[] <> "\nend\n"
]

verifyTacticExport[text_String, environment_, theorems_List, needed_List] := Block[{checked, term, modules = <||>, module, source},
    source = text <> StringJoin[tacticTypeCheck[$declarationIndex[#]]& /@ theorems];
    checked = If[ TrueQ[$assignmentSyntax],
        If[environment === None, LeanImportString[source], LeanImportString[environment, source]],
        Quiet[If[environment === None, LeanImportString[source], LeanImportString[environment, source]], LeanImport::err]
    ];
    If[! MatchQ[checked, _LeanEnvironment], bridgeFailure[If[TrueQ[$assignmentSyntax], "LeanTacticExportCheck", "LeanTacticSyntax"], "Lean did not accept the generated source.", {}]];
    WithCleanup[
        Scan[
            Function[key,
                With[{name = leanName[key]},
                    term = checked[name];
                    If[term["Kind"] =!= "theorem", bridgeFailure["LeanTacticExportCheck", "The generated module does not contain theorem `1`.", {name}]];
                    With[{axioms = term["Axioms"]},
                        If[! MatchQ[axioms, {___String}] || MemberQ[axioms, "sorryAx"], bridgeFailure["LeanTacticExportCheck", "Could not verify an admission-free Lean proof of `1`.", {name}]];
                        checkStepDecisions[checked, key, axioms, needed]
                    ];
                    (* KernelCheck replays the whole declaring module. Several
                       requested theorems in that module share a single replay. *)
                    module = term["Module"];
                    If[ ! KeyExistsQ[modules, module],
                        If[! MatchQ[term["KernelCheck"], Success["KernelChecked", _]], bridgeFailure["LeanTacticExportCheck", "Lean's kernel did not accept the module containing `1`.", {name}]];
                        AssociateTo[modules, module -> True]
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
