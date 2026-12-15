BeginPackage["Wolfram`LeanLink`"];

Begin["`Private`"];

(* Equational ProofObjects. Use the inference graph, whose edges identify
   the two premises and the precise rewrite position. Ground symbols are
   parameters shared by every premise. Only a law's bound variables may be
   instantiated. No proof function is executed and no cloud service is used. *)

equationFailure[reason_String] := Throw[Failure["EquationalProof", <|"MessageTemplate" -> "Cannot translate proof step `1`. `2`", "MessageParameters" -> {$equationKey, reason}|>], $equationFailure]

(* Keep the symbols of the input held. Application nodes have inert string
   heads, so their argument positions agree with the original proof. *)
equationArguments[args_HoldComplete] := List @@ Map[HoldComplete, args]

equationIdentifier[key_HoldComplete] := Lookup[
    $equationNames
    ,
    key
    ,
    Block[{base, name, suffix = 0},
        base = Replace[
            key,
            {HoldComplete[s_Symbol] :> SymbolName[Unevaluated[s]], HoldComplete[n_Integer] :> "num" <> If[n < 0, "Neg", ""] <> ToString[Abs[n]], _ :> "literal" <> ToString[Length[$equationNames] + 1]}
        ];
        If[! StringMatchQ[base, RegularExpression["[A-Za-z][A-Za-z0-9_]*"]], base = "v" <> StringRiffle[IntegerString[#, 16]& /@ ToCharacterCode[base], "_"]];
        If[ MemberQ[
            {
                "U",
                "Eq",
                "True",
                "False",
                "Prop",
                "Type",
                "Sort",
                "FinalGoal",
                "eqNext",
                "id",
                "congrArg",
                "theorem",
                "def",
                "in",
                "at",
                "end",
                "by",
                "fun",
                "let",
                "match",
                "if",
                "then",
                "else",
                "where",
                "do",
                "for",
                "forall",
                "instance",
                "open",
                "namespace",
                "section",
                "variable",
                "with",
                "class",
                "structure",
                "universe",
                "import",
                "axiom",
                "rfl"
            }
            ,
            base
        ] || StringMatchQ[base, ("Ax" | "SL" | "CPL" | "eqArg") ~~ DigitCharacter..],
            base = "v_" <> base
        ];
        name = base;
        While[KeyExistsQ[$equationIdentifiers, name], name = base <> "_" <> ToString[++suffix]];
        AssociateTo[$equationIdentifiers, name -> True];
        AssociateTo[$equationNames, key -> name];
        name
    ]
]

equationNode[HoldComplete[Verbatim[Pattern][s_Symbol, Verbatim[Blank][]]]] := equationIdentifier[HoldComplete[s]]

equationNode[HoldComplete[f_Symbol[args__]]] := Block[{name = equationIdentifier[HoldComplete[f]], children},
    children = equationNode /@ equationArguments[HoldComplete[args]];
    If[Lookup[$equationOperations, name, Length[children]] =!= Length[children], equationFailure["An operation has inconsistent arity."]];
    AssociateTo[$equationOperations, name -> Length[children]];
    name @@ children
]

equationNode[s : HoldComplete[_Symbol | _Integer | _String]] := equationIdentifier[s]

equationNode[_] := equationFailure["Expected a first-order term."]

equationSides[HoldForm[(Equal | Rule | TwoWayRule)[a_, b_]]] := {equationNode[HoldComplete[a]], equationNode[HoldComplete[b]]}

equationSides[_] := equationFailure["The statement is not an equation."]

equationLaw[HoldComplete[ForAll[{vars__}, body_]]] := With[{law = equationLaw[HoldComplete[body]]},
    Append[law, "Variables" -> Join[equationNode /@ equationArguments[HoldComplete[vars]], law["Variables"]]]
]

equationLaw[HoldComplete[ForAll[var_Symbol, body_]]] := equationLaw[HoldComplete[ForAll[{var}, body]]]

equationLaw[HoldComplete[Equal[a_, b_]]] := <|"Sides" -> equationSides[HoldForm[a == b]], "Variables" -> {}|>

equationLaw[_] := equationFailure["Each hypothesis must give an equation or a universally quantified equation."]

equationLaws[HoldComplete[{args___}]] := equationLaw /@ equationArguments[HoldComplete[args]]

equationLaws[one_] := {equationLaw[one]}

equationAtoms[terms_] := DeleteDuplicates[Cases[terms, _String, {0, Infinity}]]

equationVars[terms_] := Select[equationAtoms[terms], MemberQ[$equationVariables, #]&]

(* Solve first-order equalities for fresh copies of the cited lemmas'
   variables. The variables in the stated result are rigid. *)
equationUnify[constraints_List, variables_List] := Block[{todo = constraints, bindings = <||>, left, right, pair, rule},
    While[todo =!= {},
        pair = First[todo];
        todo = Rest[todo];
        {left, right} = pair;
        If[left === right, Continue[]];
        If[MemberQ[variables, right] && ! MemberQ[variables, left], {left, right} = {right, left}];
        Which[
            MemberQ[variables, left],
                If[! FreeQ[right, left], Return[None, Block]];
                rule = left -> right;
                todo = todo /. rule;
                bindings = ReplaceAll[#, rule]& /@ bindings;
                AssociateTo[bindings, rule]
            ,
            ! AtomQ[left] && ! AtomQ[right] && Head[left] === Head[right] && Length[left] === Length[right],
                todo = Join[Transpose[{List @@ left, List @@ right}], todo]
            ,
            True,
                Return[None, Block]
        ]
    ];
    bindings
]

equationFresh[lemma_, tag_, turn_] := With[{vars = lemma["Variables"], sides = lemma["Sides"]},
    With[{fresh = (tag <> #& /@ vars)},
        <|"Variables" -> fresh, "Sides" -> (If[turn === 1, sides, Reverse[sides]] /. Thread[vars -> fresh]), "Turn" -> turn, "Head" -> lemma["Head"]|>
    ]
]

equationSubterm[term_, {}] := term

equationSubterm[term_, path_List] := Fold[Function[{t, p}, If[! AtomQ[t] && IntegerQ[p] && 1 <= p <= Length[t], t[[p]], None]], term, path]

equationReplace[_, {}, value_] := value

equationReplace[term_, pos_List, value_] := ReplacePart[term, pos -> value]

equationText[key_String] := key

equationText[node_] := "(" <> StringRiffle[Prepend[Map[equationText, List @@ node], Head[node]], " "] <> ")"

equationExpr[key_String] := LeanConst[key, {}]

equationExpr[node_] := Fold[LeanApp, LeanConst[Head[node], {}], equationExpr /@ (List @@ node)]

ptlMakeEq[lhs_, rhs_] := LeanApp[LeanApp[LeanApp[LeanConst["Eq", {LeanLevelSucc[LeanLevelZero[]]}], LeanConst["U", {}]], lhs], rhs]

equationType[law_] := Fold[Function[{type, name}, LeanForall[name, LeanConst["U", {}], type, "default"]], ptlMakeEq @@ (equationExpr /@ law["Sides"]), Reverse[law["Variables"]]]

equationApply[head_, {}] := head

equationApply["id", {term_}] := term

equationApply[head_, args_List] := "(" <> StringRiffle[Prepend[args, head], " "] <> ")"

equationSymm[term_String] := If[StringStartsQ[term, "(Eq.symm "], StringDrop[StringDrop[term, StringLength["(Eq.symm "]], -1], "(Eq.symm " <> term <> ")"]

equationTrans[one_, two_] := "(Eq.trans " <> one <> " " <> two <> ")"

equationProof[lemma_, bindings_, fallback_] := Block[{args, proof},
    args = lemma["Variables"] /. Normal[bindings];
    args = args /. v_String /; StringStartsQ[v, "$"] :> fallback;
    proof = equationApply[lemma["Head"], equationText /@ args];
    If[lemma["Turn"] === 1, proof, equationSymm[proof]]
]

equationCongruence[_, {}, proof_] := proof

equationCongruence[term_, pos_, proof_] := With[{context = equationText[equationReplace[term, pos, "eqArg0"]]},
    "(congrArg (fun (eqArg0 : U) => " <> context <> ") " <> proof <> ")"
]

equationOriented[1] = {1, -1}

equationOriented[-1] = {-1, 1}

equationOriented[_] := equationFailure["A cited orientation must be 1 or -1."]

(* A critical pair rewrites the common overlap once at the root and once
   beneath it. A substitution instead rewrites one side of an equation. *)
equationInference[left_, right_, sides_, where_List, side_Integer, critical_, turns_List] := Block[{first, second, before, pattern, after, vars, overlap, result, values, field, root, changed, fallback, proof1, proof2, value},
    fallback = First[equationAtoms[sides], None];
    If[fallback === None, equationFailure["No term is available to instantiate a premise."]];
    Do[
        first = equationFresh[left, "$left", a];
        second = equationFresh[right, "$right", b];
        before = first["Sides"];
        pattern = second["Sides"];
        field = If[critical, 1, side];
        overlap = equationSubterm[before[[field]], where];
        If[overlap === None, Continue[]];
        changed = equationReplace[before[[field]], where, Last[pattern]];
        result = If[critical, {Last[before], changed}, ReplacePart[before, field -> changed]];
        vars = Join[first["Variables"], second["Variables"]];
        Do[
            after = If[reverse, Reverse[sides], sides];
            values = equationUnify[{{overlap, First[pattern]}, {First[result], First[after]}, {Last[result], Last[after]}}, vars];
            If[values === None, Continue[]];
            root = before[[field]] /. Normal[values];
            root = root /. v_String /; StringStartsQ[v, "$"] :> fallback;
            proof1 = equationProof[first, values, fallback];
            proof2 = equationCongruence[root, where, equationProof[second, values, fallback]];
            value = Which[
                critical,
                    equationTrans[equationSymm[proof1], proof2]
                ,
                field === 1,
                    equationTrans[equationSymm[proof2], proof1]
                ,
                True,
                    equationTrans[proof1, proof2]
            ];
            Return[If[reverse, equationSymm[value], value], Block]
            ,
            {reverse, {False, True}}
        ]
        ,
        {a, equationOriented[First[turns]]}
        ,
        {b, equationOriented[Last[turns]]}
    ];
    equationFailure["The cited equations do not derive this statement at the recorded position."]
]

equationLambda[{}, body_] := body

equationLambda[vars_List, body_] := "(fun (" <> StringRiffle[vars, " "] <> " : U) => " <> body <> ")"

(* FindEquationalProof can reorder laws, reverse an equality, and choose
   different formal variables. Match the actual sides, never the row number. *)
equationAxiom[sides_, laws_] := Block[{fresh, values, proof, vars = equationVars[sides]},
    Do[
        fresh = equationFresh[law, "$law", turn];
        values = equationUnify[Transpose[{fresh["Sides"], sides}], fresh["Variables"]];
        If[ AssociationQ[values],
            proof = equationProof[fresh, values, First[equationAtoms[sides]]];
            Return[<|"Head" -> equationLambda[vars, proof], "Variables" -> vars, "Sides" -> sides, "Premise" -> law["Head"]|>, Block]
        ]
        ,
        {law, laws}
        ,
        {turn, {1, -1}}
    ];
    equationFailure["The axiom is not an instance of an original premise."]
]

equationHypothesis[sides_, goal_] := Block[{target, values},
    Do[
        target = If[turn === 1, goal["Sides"], Reverse[goal["Sides"]]];
        values = equationUnify[Transpose[{sides, target}], equationVars[sides]];
        If[AssociationQ[values], Return[<|"Goal" -> True, "Head" -> If[turn === 1, "id", "Eq.symm"], "Variables" -> {}, "Sides" -> target, "Instantiation" -> Normal[values]|>, Block]]
        ,
        {turn, {1, -1}}
    ];
    equationFailure["The hypothesis is not the stated goal."]
]

equationDeclaration[name_, result_, extra_, proof_, base_] := Block[{binders, type, names, script},
    binders = Join[base, extra];
    names = Join[First /@ binders, result["Variables"]];
    type = Fold[LeanForall[First[#2], Last[#2], #1, "default"]&, equationType[result], Reverse[binders]];
    script = {If[names === {}, Nothing, LeanTactic["intro", names]], LeanTactic["exact " <> proof]};
    LeanTerm[<|"Name" -> name, "Kind" -> "theorem", "_TypeExpr" -> type, "_Tactic" -> LeanTactic[script]|>]
]

(* The symbolic tactic starts from the fully quantified type. In source,
   give the same telescope in the theorem header so Lean opens it at once.
   The tactic trace then has one inference per derived equation instead
   of a chain of goals reintroducing all the laws at every step. *)
equationSource[name_, type_, LeanTactic[{LeanTactic["intro", names_List], tactic_LeanTactic}]] := Block[{body = type, binders = CreateDataStructure["DynamicArray"]},
    Do[
        If[! MatchQ[body, LeanForall[variable, _, _, "default"]], Return[$Failed, Block]];
        binders["Append", binderSource[variable, leanSource[body[[2]]], "default"]];
        body = body[[3]]
        ,
        {variable, names}
    ];
    "theorem " <> name <> " " <> StringRiffle[Normal[binders], " "] <> " : " <> leanSource[body] <> " := by\n" <> tacticSource[tactic] <> "\n"
]

equationSource[name_, type_, LeanTactic[{tactic_LeanTactic}]] := "theorem " <> name <> " : " <> leanSource[type] <> " := by\n" <> tacticSource[tactic] <> "\n"

equationSource[_, _, _] := $Failed

equationStepName[{"Conclusion", _}] := "FinalGoal"

equationStepName[{"SubstitutionLemma", n_Integer}] := "SL" <> ToString[n]

equationStepName[{"CriticalPairLemma", n_Integer}] := "CPL" <> ToString[n]

equationStepName[_] := equationFailure["Unknown proof step."]

(* A row deriving a simplified goal from the hypothesis is a backwards
   implication. Prove that the new goal implies the original one. At the
   conclusion the last two sides must coincide, so reflexivity discharges it.
   In particular the hypothesis is never introduced as an axiom. *)
equationGoalStep[input_, construct_, result_, facts_, conclusion_] := Block[{sides, reduced, next, proof, substitutions = input["Instantiation"]},
    sides = result /. substitutions;
    If[conclusion && First[sides] =!= Last[sides], equationFailure["The conclusion does not close by reflexivity."]];
    next = If[conclusion, "(rfl : " <> equationText[First[sides]] <> " = " <> equationText[Last[sides]] <> ")", "eqNext"];
    reduced = <|"Head" -> next, "Sides" -> sides, "Variables" -> {}|>;
    proof = equationInference[reduced, construct, input["Sides"], facts["Position"], facts["Side"], False, {facts["InputOrientation"], -facts["Orientation"]}];
    <|"Goal" -> True, "Instantiation" -> substitutions, "Sides" -> sides, "Variables" -> {}, "Proof" -> equationApply[input["Head"], {proof}]|>
]

equationDerive[key_, sides_, facts_, premises_] := Block[{critical = First[key] === "CriticalPairLemma", turns, input, construct, term},
    {input, construct} = premises;
    If[! AllTrue[premises, AssociationQ] || TrueQ[construct["Goal"]], equationFailure["Unknown or circular premise."]];
    If[! MatchQ[facts["Position"], {___Integer}] || ! MemberQ[{1, 2}, If[critical, 1, facts["Side"]]], equationFailure["A substitution needs a valid path and side."]];
    If[TrueQ[input["Goal"]] && ! critical, Return[equationGoalStep[input, construct, sides, facts, First[key] === "Conclusion"], Block]];
    If[TrueQ[input["Goal"]] || First[key] === "Conclusion", equationFailure["A conclusion must discharge the hypothesis."]];
    turns = If[critical, {facts["Orientation"], facts["MatchingOrientation"]}, {facts["InputOrientation"], facts["Orientation"]}];
    term = equationInference[input, construct, sides, facts["Position"], Lookup[facts, "Side", 1], critical, turns];
    <|"Variables" -> equationVars[sides], "Sides" -> sides, "Proof" -> term|>
]

equationGraph[rows_, goal_, laws_, base_] := Block[{lemmas = <||>, declarations = <||>, links = <||>, row, facts, sides, inputs, name, extra, result, lemma, conclusion, link},
    Do[
        $equationKey = key;
        row = rows[key];
        If[! MatchQ[key, {_String, _Integer}] || ! AssociationQ[row], equationFailure["Invalid equation or step identifier."]];
        facts = row["Proof"];
        sides = equationSides[row["Statement"]];
        lemma = Switch[ First[key],
            "Axiom",
                equationAxiom[sides, laws]
            ,
            "Hypothesis",
                equationHypothesis[sides, goal]
            ,
            _,
                name = equationStepName[key];
                If[! AssociationQ[facts], equationFailure["Missing inference data."]];
                conclusion = First[key] === "Conclusion";
                inputs = If[First[key] === "CriticalPairLemma", {facts["Construct"], facts["MatchingConstruct"]}, {facts["Input"], facts["Construct"]}];
                result = equationDerive[key, sides, facts, lemmas /@ inputs];
                extra = If[TrueQ[result["Goal"]] && ! conclusion, {{"eqNext", equationType[result]}}, {}];
                link = Join[<|"Key" -> key, "Inputs" -> inputs|>, KeyTake[facts, {"Position", "Side", "Orientation", "InputOrientation", "MatchingOrientation"}]];
                AssociateTo[links, name -> link];
                AssociateTo[declarations, name -> equationDeclaration[name, If[TrueQ[result["Goal"]], goal, result], extra, result["Proof"], base]];
                Append[KeyDrop[result, "Proof"], "Head" -> equationApply[name, First /@ base]]
        ];
        AssociateTo[lemmas, key -> lemma];
        If[First[key] === "Conclusion", Break[]]
        ,
        {key, Keys[rows]}
    ];
    If[! KeyExistsQ[declarations, "FinalGoal"], equationFailure["The proof does not reach a conclusion."]];
    Join[declarations, <|"_DeclOrder" -> Keys[declarations], "_ProofObjectLinks" -> links|>]
]

ProofToLean[proof : HoldPattern[ProofObject["EquationalLogic", rawGoal_, laws_, meta_Association]]] := Catch[
    Block[{
        $equationKey = "Statement",
        $equationNames = <||>,
        $equationIdentifiers = <||>,
        $equationOperations = <||>,
        $equationVariables,
        goals,
        goal,
        premises,
        constants,
        variables,
        names,
        base,
        rows,
        data,
        source
    },
        goals = equationLaws[HoldComplete[rawGoal]];
        If[Length[goals] =!= 1, equationFailure["Give an equational proof of one statement."]];
        premises = MapIndexed[Append[#1, "Head" -> "Ax" <> ToString[First[#2]]]&, equationLaws[HoldComplete[laws]]];
        $equationVariables = With[{vars = meta["Variables"]},
            equationNode /@ equationArguments[HoldComplete[vars] /. HoldComplete[{v___}] :> HoldComplete[v]]
        ];
        variables = DeleteDuplicates[Join[First[goals]["Variables"], equationVars[First[goals]["Sides"]]]];
        names = Table["eqArg" <> ToString[i], {i, Length[variables]}];
        goal = <|"Variables" -> {}, "Sides" -> (First[goals]["Sides"] /. Thread[variables -> names])|>;
        constants = DeleteDuplicates[Join[equationAtoms[goal["Sides"]], Catenate[Complement[equationAtoms[#["Sides"]], #["Variables"]]& /@ premises]]];
        If[Intersection[constants, Keys[$equationOperations]] =!= {}, equationFailure["A name occurs both as an operation and a parameter."]];
        base = Join[{#, LeanConst["U", {}]}& /@ constants, {#["Head"], equationType[#]}& /@ premises];
        rows = Normal[proof["ProofDataset"]];
        If[! AssociationQ[rows], equationFailure["No equation graph is available."]];
        data = equationGraph[rows, goal, premises, base];
        AssociateTo[data, "_Preamble" -> <|"TypeAxiom" -> "U", "Operators" -> $equationOperations|>];
        source = LeanExportString[LeanEnvironment[data]];
        LeanEnvironment[Append[data, "_Source" -> source]]
    ]
    ,
    $equationFailure
]

ProofToLean[_ProofObject] := Failure["EquationalProof", <|"MessageTemplate" -> "Expected an equational ProofObject."|>]

End[];

EndPackage[];
