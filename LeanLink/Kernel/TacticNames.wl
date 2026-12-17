(* ::Package:: *)

(* Loaded in the TypeTheory bridge's private context. *)

(* Named TypeTheory tactics for authored Lean tactics. For each checked step of an authored tactic, the named TypeTheory
   tactics that tactic corresponds to are applied to the state the step started from, and kept only when they leave the
   goals the checked refinement leaves. The checked script is unchanged: a named tactic is a verified alternative to a
   step, recorded with it, never the step itself. *)

$namedTactics = False

namedScope[name_String] := namedScope[name] = Symbol["WolframInstitute`TypeTheory`PackageScope`" <> name]

(* Open goals with references by position, so that the goals a refinement labels and those a tactic makes compare. *)
namedGoals[state_] := Block[{goals = state["CoreGoals"], rules},
    rules = Flatten[MapIndexed[Function[{goal, position}, If[goal["Id"] === None, {}, {coreHead["metavariable"][goal["Id"]] -> coreHead["metavariable"][First[position]]}]], goals]];
    KeyDrop[#, "Id"]& /@ (goals /. rules)
]

namedClosedGoal[goal_] := closedReplayGoal[goal, Length[goal["Context"]]]

(* "Identical", "Equal" (definitionally, each goal closed over its own hypotheses) or None *)
namedMatch[env_, named_, checked_] := Which[
    named === checked,
        "Identical"
    ,
    Length[named] === Length[checked] && AllTrue[Transpose[{named, checked}], Function[pair, TrueQ[TimeConstrained[replayEqualQ[env, namedClosedGoal[pair[[1]]], namedClosedGoal[pair[[2]]]], 5, False]]]],
        "Equal"
    ,
    True,
        None
]

namedApply[state_, tactics_List] := Fold[
    Function[{current, tactic},
        If[ MatchQ[current, TypeTheoryProof[_Association]],
            Replace[
                TimeConstrained[Quiet[Catch[tactic[current], _, Function[{value, tag}, $Failed]]], 8, $Failed],
                Except[TypeTheoryProof[_Association]] -> $Failed
            ],
            current
        ]
    ],
    state,
    tactics
]

(* The text of the authored tactic a step comes from. A rewrite rule is an authored event of its own under the rule
   list of rw, rewrite or rwa: it reads as rw [rule], with the location of the whole tactic. *)
namedSource[events_, event_] := Block[{source = Replace[event["source"], Except[_String] -> ""], parent, outer, at},
    parent = Lookup[events, event["parent"], <||>];
    If[event["kind"] =!= "null" || ! MatchQ[Lookup[parent, "kind", ""], "Lean.Parser.Tactic.rewriteSeq" | "Lean.Parser.Tactic.rwSeq"], Return[source, Block]];
    outer = Replace[Lookup[parent, "source", ""], Except[_String] -> ""];
    at = First[StringCases[outer, RegularExpression["\\]\\s*(at\\s+[A-Za-z_][A-Za-z0-9_']*)\\s*$"] :> " $1"], ""];
    "rw [" <> StringTrim[StringTrim[source], ","] <> "]" <> at
]

(* Lean reads a name inside a declaration also under each namespace the declaration's own name lies in: in Nat.foo the
   name add_comm can mean Nat.add_comm. *)
namedNamespaces[line_String, pre_, theorem_String] := Block[{env = pre["Environment"], locals = localTacticNames[pre], parts = Most[StringSplit[theorem, "."]], prefixes},
    prefixes = Reverse[Table[StringRiffle[Take[parts, n], "."], {n, Length[parts]}]];
    Association @ Map[
        Function[name, With[{found = SelectFirst[(# <> "." <> name)& /@ prefixes, KeyExistsQ[env, #]&, None]}, If[found === None, Nothing, name -> found]]],
        Select[DeleteDuplicates[StringCases[line, $leanTacticName]], ! MemberQ[locals, #] && ! KeyExistsQ[env, #]&]
    ]
]

namedRewrites[line_String] := Block[{parts, at, rules},
    parts = StringCases[line, RegularExpression["^(?:rw|rewrite)\\s*\\[([^\\[\\]]+)\\]\\s*(?:at\\s+([A-Za-z_][A-Za-z0-9_']*))?$"] :> {"$1", "$2"}];
    If[Length[parts] =!= 1, Return[$Failed, Block]];
    at = Replace[Last[First[parts]], "" -> None];
    rules = StringTrim /@ StringSplit[First[First[parts]], ",", All];
    If[MemberQ[rules, ""], Return[$Failed, Block]];
    rules = sourceRewrite[#, at]& /@ rules;
    If[MemberQ[rules, $Failed], $Failed, rules]
]

(* The alternatives the text of one tactic gives, each a list of named tactics, in the names table of the state. Lean's
   rfl, also the one that closes rw, proves a ↔ a by Iff.refl. Where every argument Lean leaves to inference is _,
   which TypeTheory has no surface term for, exact f _ is Apply of f. *)
namedTextAlternatives[line_String, pre_, extra_Association] := Block[{$tacticNames, words = StringSplit[line], word, tactic, rules},
    $tacticNames = KeyDrop[Join[extra, importTacticNames[pre["Environment"]]], localTacticNames[pre]];
    word = First[words, ""];
    Switch[ word,
        "]",
            {{TypeTheoryTactic["Reflexivity"]}, {TypeTheoryTactic["Apply", "Iff.refl"]}}
        ,
        "rfl",
            If[line === "rfl", {{TypeTheoryTactic["Reflexivity"]}, {TypeTheoryTactic["Apply", "Iff.refl"]}}, {}]
        ,
        "rw" | "rewrite",
            rules = namedRewrites[line];
            If[rules === $Failed, {}, {rules, Append[rules, TypeTheoryTactic["Reflexivity"]]}]
        ,
        "exact" | "apply",
            tactic = translateLeanTactic[line];
            Join[
                If[tactic === $Failed || ! FreeQ[tactic, "_"], {}, {{tactic}}],
                If[ Length[words] >= 3 && AllTrue[Drop[words, 2], # === "_"&] && StringMatchQ[words[[2]], $leanTacticName],
                    With[{head = Lookup[$tacticNames, words[[2]], words[[2]]]}, {{TypeTheoryTactic["Apply", head]}}],
                    {}
                ]
            ]
        ,
        "intro" | "assumption" | "constructor" | "decide" | "use",
            tactic = translateLeanTactic[line];
            If[tactic === $Failed, {}, {{tactic}}]
        ,
        _,
            {}
    ]
]

(* The rule of a rewrite as Lean's checked step holds it, every argument found. Lean writes the step as
   Eq.mpr (id (congrArg motive rule)) goal, and a rule read right to left as Eq.symm of the lemma. *)
namedSpine[term_] := Block[{head = term, arguments = {}},
    While[MatchQ[head, coreHead["application"][_, _]], PrependTo[arguments, Last[head]]; head = First[head]];
    {head, arguments}
]

namedConstantQ[term_, name_String, count_Integer] := With[{spine = namedSpine[term]}, MatchQ[First[spine], coreHead["constantReference"][HoldComplete[name], ___]] && Length[Last[spine]] === count]

namedRule[term_] := Block[{budget = 40000}, namedRuleIn[term]]

namedRuleIn[term_] := Which[
    budget-- <= 0,
        None
    ,
    namedConstantQ[term, "congrArg", 6],
        Last[Last[namedSpine[term]]]
    ,
    AtomQ[term] || MatchQ[term, _HoldComplete],
        None
    ,
    True,
        Block[{found = None}, Scan[Function[part, found = namedRuleIn[part]; If[found =!= None, Return[found, Block]]], List @@ term]; found]
]

namedElaboratedRewrite[pre_, post_, at_] := Block[{data = tacticProofData[pre], goal, solution, rule, direction = "LeftToRight", held},
    goal = First[data["Goals"]];
    solution = Lookup[tacticProofData[post]["Assignments"], goal, None];
    rule = If[solution === None, None, namedRule[solution]];
    If[rule === None, Return[$Failed, Block]];
    If[namedConstantQ[rule, "Eq.symm", 4], rule = Last[Last[namedSpine[rule]]]; direction = "RightToLeft"];
    If[! FreeQ[rule, coreHead["metavariable"][_]], Return[$Failed, Block]];
    held = Quiet[namedScope["catchKernelFailure"][namedScope["heldFromSyntax"][namedScope["delaborate"][pre["Environment"], namedScope["currentGoal"][data, goal]["Context"], rule]]]];
    (* TypeTheoryTactic holds its arguments: put in the direction and location before it is made *)
    With[{d = direction, h = at},
        Replace[held, {HoldComplete[x_] :> If[h === None, TypeTheoryTactic["Rewrite", x, d], TypeTheoryTactic["Rewrite", x, d, "At" -> h]], _ -> $Failed}]
    ]
]

(* <|"Lean" -> text, "Tactics" -> {named tactic, ...}, "Reading" -> "Text" | "Namespace" | "Elaborated", "Match" -> ...|>
   for the first alternative that leaves the checked goals, or None. Text reads the tactic as written, Namespace also
   under the theorem's namespaces, and Elaborated, for a rewrite rule, takes the rule with its arguments from the
   checked step. TypeTheory's Rewrite also closes an equation its rewriting makes true by computation, which Lean leaves
   to the rfl that ends rw: a rule matches "WithClosingRfl" when its goals are the checked ones after that rfl. *)
namedStep[env_, theorem_String, events_, record_Association, pre_, post_] := Block[{event, line, checked, closed, extra, readings, found = None, at, elaborated},
    If[! IntegerQ[record["SourceEvent"]] || ! KeyExistsQ[events, record["SourceEvent"]] || tacticProofData[pre]["Goals"] === {}, Return[None, Block]];
    event = events[record["SourceEvent"]];
    line = StringRiffle[DeleteCases[StringTrim /@ StringSplit[namedSource[events, event], "\n"], ""], " "];
    If[line === "", Return[None, Block]];
    checked = namedGoals[post];
    closed = If[ StringStartsQ[line, "rw ["],
        Replace[namedApply[post, {TypeTheoryTactic["Reflexivity"]}], {state : TypeTheoryProof[_Association] /; Length[state["CoreGoals"]] < Length[post["CoreGoals"]] :> namedGoals[state], _ -> None}],
        None
    ];
    extra = namedNamespaces[line, pre, theorem];
    readings = {"Text" -> namedTextAlternatives[line, pre, <||>]};
    If[extra =!= <||>, AppendTo[readings, "Namespace" -> namedTextAlternatives[line, pre, extra]]];
    If[ StringStartsQ[line, "rw ["] && ! StringContainsQ[line, ","],
        at = First[StringCases[line, RegularExpression["\\]\\s*at\\s+([A-Za-z_][A-Za-z0-9_']*)\\s*$"] :> "$1"], None];
        elaborated = TimeConstrained[namedElaboratedRewrite[pre, post, at], 8, $Failed];
        If[elaborated =!= $Failed, AppendTo[readings, "Elaborated" -> {{elaborated}}]]
    ];
    Do[
        Do[
            With[{result = namedApply[pre, tactics]},
                If[ result =!= $Failed,
                    With[{match = Replace[namedMatch[env, namedGoals[result], checked], None :> If[closed === None || namedMatch[env, namedGoals[result], closed] === None, None, "WithClosingRfl"]]},
                        If[match =!= None, found = <|"Lean" -> line, "Tactics" -> tactics, "Reading" -> First[reading], "Match" -> match|>; Break[]]
                    ]
                ]
            ]
            ,
            {tactics, Last[reading]}
        ];
        If[found =!= None, Break[]]
        ,
        {reading, readings}
    ];
    found
]
