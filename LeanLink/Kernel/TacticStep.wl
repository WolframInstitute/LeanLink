(* ::Package:: *)

(* Elaborate an interactive tactic with the tactic extensions of the
   selected Lean environment. The TypeTheory goal stays open until Refine
   has checked the assignment against it, including all its holes. *)

$stepGoalFn := With[{function = Quiet[LibraryFunctionLoad[$ShimLib, "leanlink_wl_step_goal", {Integer, "UTF8String"}, {Integer, 1}]]},
    If[MatchQ[function, _LibraryFunction], $stepGoalFn = function, $Failed]
]

stepHandle[None] := getOrLoadEnv[resolveProjDir[Automatic], {"Init"}]

stepHandle[context_LeanEnvironment] := extractHandle[context]

stepRequest[handle_, request_] := Block[{function = $stepGoalFn, result},
    If[! IntegerQ[handle] || ! liveEnvironmentQ[handle], bridgeFailure["NoHandle", "A loaded Lean environment is required.", {}]];
    If[! MatchQ[function, _LibraryFunction], bridgeFailure["TacticStepUnavailable", "The installed LeanLink library does not support interactive TypeTheory goals.", {}]];
    result = Quiet[decodeWXF[function[handle, utf8Text[refineOrigin[request]]]]];
    If[ ! AssociationQ[result] || ! TrueQ[result["ok"]] || ! AssociationQ[result["value"]],
        bridgeFailure["LeanTacticFailed", "Lean rejected the tactic. `1`", {If[AssociationQ[result], result["error"], "Invalid response from the Lean kernel."]}]
    ];
    result["value"]
]

(* A delayed abstraction whose body has acquired descendants no longer
   has an open goal label of its own. Fresh replay allocates new internal
   ids for it. Compare by creation order before using those fresh ids. *)
stepDelayedIds[data_] := Keys[Lookup[data, "DelayedHoles", <||>]]

stepCanonicalGoals[proof_] := Block[{data = tacticProofData[proof], ids, rules, row},
    ids = stepDelayedIds[data];
    If[ids === {}, Return[proof["CoreGoals"], Block]];
    rules = Join[
        MapIndexed[Function[{k, index}, Construct[coreHead["metavariable"], k] -> Construct[coreHead["metavariable"], openStepHole[First[index]]]], data["Goals"]],
        MapIndexed[Function[{k, index}, Construct[coreHead["metavariable"], k] -> Construct[coreHead["metavariable"], suspendedStepHole[First[index]]]], ids]
    ];
    MapThread[
        Function[{id, goal},
            row = WolframInstitute`TypeTheory`PackageScope`currentGoal[data, id];
            {goal["Id"], goal["Case"], assignmentClosure[row["Type"], row["Context"], "dependentFunctionType"] /. rules}
        ]
        ,
        {data["Goals"], proof["CoreGoals"]}
    ]
]

(* Extending the dependency environment must leave the entire preceding
   proof unchanged. Replay its recorded actions before taking another step. *)
extendStepProof[proof_, seed_] := Block[{data = tacticProofData[proof], initial, result},
    If[proof["Environment"] === seed, Return[proof, Block]];
    initial = WolframInstitute`TypeTheory`PackageScope`newProofState[seed, data["Statement"], data["UniverseParameters"]];
    If[KeyExistsQ[data, "LeanLinkTargets"], initial = withheldGoals[initial, data["LeanLinkTargets"]]];
    result = Fold[replayAction[#1, #2, "prefix"]&, initial, proof["Tactics"]];
    If[ result["Tactics"] =!= proof["Tactics"] || Length[stepDelayedIds[tacticProofData[result]]] =!= Length[stepDelayedIds[data]] || stepCanonicalGoals[result] =!= stepCanonicalGoals[proof],
        bridgeFailure["TacticPrefix", "The previous steps did not reproduce the current goals.", {}]
    ];
    result
]

selectedFirst[list_, k_] := Prepend[Delete[list, k], list[[k]]]

(* Moving a goal to the front leaves the relative order of every
   untouched goal intact. Keep the longest such suffix of the requested
   order, then bring only the remaining goals to the front. *)
stepFocusOrder[order_, target_] := With[{positions = Lookup[AssociationThread[order, Range[Length[order]]], target]},
    Reverse[Take[target, Max[0, Flatten[Position[Differences[positions], _?Negative, {1}]]]]]
]

(* A shim can supply an identity refinement for a command that leaves
   its first goal unassigned. Recognize it only when the child is the
   very same goal, the term is its hole, and the complete telescopes
   agree up to a permutation. Never drop a real assignment. *)
identityStepQ[response_] := Block[{steps = response["steps"], head, row, goal},
    If[Length[steps] =!= 1 || Length[First[steps]["goals"]] =!= 1, Return[False, Block]];
    row = First[steps];
    goal = First[row["goals"]];
    head = row["id"];
    head === goal["id"]
    && head === First[response["before"]]["id"]
    && Length[goal["locals"]] === goal["inherited"]
    && SortBy[response["before"], #["id"]&] === SortBy[response["final"], #["id"]&]
    && replayCore[row["assignment"], <|head -> 1|>] === Construct[coreHead["metavariable"], 1]
]

(* Goal selectors, skip and successful guards can leave all assignments
   untouched. TypeTheory can record their source on the Focus action.
   An older Focus accepts just the selector. In that case preserve its
   previous action list, including the empty list for an unchanged goal. *)
focusWithOrigin[state_, selector_, position_, text_String, group_Integer] := Block[{action, result},
    action = With[{origin = refineOrigin[<|
        "Kind" -> "LeanFocus", "Source" -> text, "Position" -> position, "Selector" -> selector,
        "TacticIndex" -> Length[state["Tactics"]] + 1, "Group" -> group
    |>]},
        TypeTheoryTactic["Focus", selector, "Origin" -> origin]
    ];
    result = action[state];
    If[ MatchQ[result, Failure["UnknownTactic", _]],
        Return[If[position === 1, state, replayAction[state, TypeTheoryTactic["Focus", selector], position]], Block]
    ];
    If[! MatchQ[result, TypeTheoryProof[_Association]],
        bridgeFailure["TacticGoalOrder", "TypeTheory could not select goal `1`.", {position}]
    ];
    result
]

selectStepGoal[state_, 1] := state

selectStepGoal[state_, k_Integer, recorded_ : None] := Block[{before = state["CoreGoals"], id, selector, result, permutation, renamed},
    id = before[[k]]["Id"];
    selector = If[StringQ[id] && k =!= 1, id, k];
    result = If[ recorded === None,
        With[{target = selector}, replayAction[state, TypeTheoryTactic["Focus", target], k]],
        focusWithOrigin[state, selector, k, First[recorded], Last[recorded]]
    ];
    permutation = selectedFirst[Range[Length[before]], k];
    renamed = before[[permutation]] /. MapIndexed[Function[{old, position}, Construct[coreHead["metavariable"], old] -> Construct[coreHead["metavariable"], First[position]]], permutation];
    If[result["CoreGoals"] =!= renamed, bridgeFailure["TacticGoalOrder", "Selecting goal `1` did not preserve the other open goals.", {k}]];
    result
]

(* A refinement can lift its entire local telescope, as induction and
   clear do. Its old hypotheses then have to disappear as well. Choose
   them by position to distinguish even homonymous shadowed binders. *)
trimStepGoal[state_, count_Integer] := Block[{before = state["CoreGoals"], expected, action, result},
    expected = ReplacePart[before, {1, Key["Context"]} -> Drop[First[before]["Context"], count]];
    action = TypeTheoryTactic @@ Prepend[Range[count], "Clear"];
    result = replayAction[state, action, First[before]["Id"]];
    If[result["CoreGoals"] =!= expected, bridgeFailure["TacticGoalMismatch", "Clearing old hypotheses changed the remaining context.", {}]];
    result
]

stepHoleNames[goals_, order_] := AssociationThread[order, MapIndexed[Function[{goal, pos}, Replace[goal["Id"], None -> First[pos]]], goals]]

(* A suspended function is never passed to a tactic as an extra goal.
   Verify its occurrences against the original hole, or the completed
   function when this step discharged the last goal inside its body.
   Reopen the telescope first so no binder captures a free variable. *)
stepSnapshotType[data_, goal_, id_, entry_, holes_, suspended_] := Block[{target, used, fvars, rules, view},
    target = replayCore[entry["target"], Join[holes, suspended]];
    If[suspended === <||>, Return[target, Block]];
    used = Cases[assignmentDependencies[target], suspendedStepHole[n_Integer] :> n];
    If[used === {}, Return[target, Block]];
    fvars = MapIndexed[Function[{old, pos}, Construct[coreHead["freeVariable"], old] -> Construct[coreHead["freeVariable"], -First[pos]]], Keys[data["Metavariables"][id]["Context"]]];
    rules = Function[n,
        Construct[coreHead["metavariable"], suspendedStepHole[n]] -> (WolframInstitute`TypeTheory`PackageScope`instantiateProofTerm[data, Construct[coreHead["metavariable"], n]] /. fvars)
    ] /@ used;
    view = unpackTelescope[<|"id" -> entry["id"], "case" -> Null, "locals" -> (<|"let" -> KeyExistsQ[#, "Value"]|>& /@ goal["Context"])|>, target, 0];
    closedReplayGoal[reuseReplayGoal[view, rules, 0], Length[goal["Context"]]]
]

(* A completed body can acquire extra lambda applications when Refine
   closes its lifted holes. A sibling may still mention a second, open
   witness. The kernel's closed comparison cannot reduce that goal.
   Contract only applications to bound variables. A computed function
   with explicit arguments can have the form let f := value; @f x y.
   Eliminate that let only if f occurs once, as the head. Neither rule
   duplicates a term or assigns an open hole. *)
stepFunctionLetQ[term_] := With[{spine = WolframInstitute`TypeTheory`PackageScope`applicationSpine[term[[4]]]},
    First[spine] === WolframInstitute`TypeTheory`PackageScope`boundVariable[0]
    && Last[spine] =!= {}
    && AllTrue[Last[spine], MatchQ[#, WolframInstitute`TypeTheory`PackageScope`boundVariable[_Integer ? Positive]]&]
]

stepBetaPass[type_] := Block[{redexes, local, rules},
    redexes = DeleteDuplicates[Cases[
        type,
        WolframInstitute`TypeTheory`PackageScope`application[_WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction, _WolframInstitute`TypeTheory`PackageScope`boundVariable],
        {0, Infinity}
    ]];
    (* The surrounding core heads hold their arguments. Compute each
       substitution before putting it back under such a head. *)
    rules = Function[redex, Verbatim[redex] -> WolframInstitute`TypeTheory`PackageScope`instantiateBoundVariable[redex[[1, 3]], redex[[2]]]] /@ redexes;
    local = Select[DeleteDuplicates[Cases[type, _WolframInstitute`TypeTheory`PackageScope`localDefinition, {0, Infinity}]], stepFunctionLetQ];
    type /. Join[rules, Function[term, Verbatim[term] -> WolframInstitute`TypeTheory`PackageScope`instantiateBoundVariable[term[[4]], term[[3]]]] /@ local]
]

stepBetaForm[type_] := FixedPoint[stepBetaPass, type]

stepGoalEqualQ[seed_, observed_, expected_] := replayEqualQ[seed, observed, expected] || (! FreeQ[observed, _WolframInstitute`TypeTheory`PackageScope`metavariable] && SameQ[stepBetaForm[observed], stepBetaForm[expected]])

(* Read back every goal, including siblings whose types may have changed
   by unification when a witness was assigned. *)
verifyStepGoals[seed_, proof_, goals_, rows_, order_, suspended_] := Block[{holes = stepHoleNames[goals, order], data = tacticProofData[proof]},
    If[ Length[goals] =!= Length[rows] || (#["id"]& /@ rows) =!= order || Intersection[order, Keys[suspended]] =!= {},
        bridgeFailure["TacticGoalCount", "The returned goal order does not match the proof state.", {}]
    ];
    MapThread[
        Function[{goal, entry, id},
            If[ ! stepGoalEqualQ[seed, closedReplayGoal[goal, Length[goal["Context"]]], stepSnapshotType[data, goal, id, entry, holes, suspended]],
                bridgeFailure["TacticGoalMismatch", "Goal `1` differs between Lean and TypeTheory.", {entry["id"]}]
            ]
        ]
        ,
        {goals, rows, data["Goals"]}
    ]
]

(* Compare each partial assignment with the corresponding goal, regardless
   of which goal was first on entry. A permutation is a sequence of Focus
   actions. The native ids never substitute for checked TypeTheory terms. *)
commitLeanStep[proof_, goals_, text_, handle_, request_, plan_] := commitStepResponse[proof, goals, text, handle, request, plan, stepRequest[handle, request]]

commitStepResponse[proof_, goals_, text_, handle_, request_, plan_, response_] := Block[{auxiliary},
    auxiliary = Lookup[response, "auxiliaryEnvironment", None];
    If[ auxiliary === None,
        checkLeanStep[proof, goals, text, handle, request, plan, response]
        ,
        If[! IntegerQ[auxiliary] || auxiliary <= 0 || auxiliary === handle, bridgeFailure["TacticEnvironment", "Lean returned an invalid auxiliary environment.", {}]];
        WithCleanup[checkLeanStep[proof, goals, text, auxiliary, request, plan, response], $freeEnvFn[auxiliary]]
    ]
]

checkLeanStep[proof_, goals_, text_, handle_, request_, plan_, response_] := Block[{
    constants,
    seed,
    before,
    state,
    entries,
    raw,
    ids,
    choices,
    expected,
    term,
    action,
    after,
    offset,
    origin,
    order,
    targetOrder,
    i,
    current,
    previous,
    ordinal,
    step,
    steps,
    group,
    clear = <||>,
    surplus,
    existing,
    suspended,
    $goalUniverses = AssociationThread[request["levels"], tacticProofData[proof]["UniverseParameters"]]
},
    before = response["before"];
    suspended = response["suspended"];
    If[
        ! ListQ[suspended] || ! DuplicateFreeQ[#["id"]& /@ suspended] || ! DuplicateFreeQ[#["position"]& /@ suspended] || ! AllTrue[
            suspended,
            StringQ[#["id"]] && KeyExistsQ[plan["Holes"], #["position"]]&
        ],
        bridgeFailure["TacticDependency", "The suspended witness references do not match the goal telescope.", {}]
    ];
    suspended = Association[Function[entry, entry["id"] -> suspendedStepHole[plan["Holes"][entry["position"]]]] /@ suspended];
    order = #["id"]& /@ before;
    targetOrder = response["after"];
    If[Length[order] =!= Length[goals] || ! DuplicateFreeQ[order] || ! DuplicateFreeQ[targetOrder], bridgeFailure["TacticGoalCount", "Lean returned the wrong set of open goals.", {}]];
    constants = Union @@ Cases[response, item : KeyValuePattern[{"wxfHex" -> _String}] :> item["constants"], Infinity];
    withImportState[
        handle
        ,
        seed = goalDependencySeed[proof["Environment"], If[constants === {}, {}, bridgeCone[constants]], "TypeTheory.LeanLinkGoalProbe", Lookup[tacticProofData[proof], "LeanLinkTargets", {}]];
        verifyStepGoals[seed, proof, goals, before, order, suspended];
        state = extendStepProof[proof, seed];
        If[ suspended =!= <||>,
            With[{ids = AssociationThread[stepDelayedIds[tacticProofData[proof]], stepDelayedIds[tacticProofData[state]]]},
                suspended = suspended /. suspendedStepHole[id_Integer] :> suspendedStepHole[ids[id]]
            ]
        ];
        group = Length[state["Tactics"]] + 1;
        steps = If[
            identityStepQ[response] && MatchQ[TypeTheoryTactic["Focus", 1, "Origin" -> ""][state], TypeTheoryProof[_Association]],
            {},
            response["steps"]
        ];
        Do[
            i = FirstPosition[order, step["id"]];
            If[! MatchQ[i, {_Integer}], bridgeFailure["TacticGoalID", "Lean assigned a missing goal.", {}]];
            ordinal = First[i];
            state = selectStepGoal[state, ordinal];
            order = selectedFirst[order, ordinal];
            previous = state["CoreGoals"];
            current = First[previous];
            entries = step["goals"];
            raw = #["id"]& /@ entries;
            If[Intersection[raw, Rest[order]] =!= {}, bridgeFailure["TacticGoalID", "A tactic identified two independent input goals.", {}]];
            offset = Length[state["Tactics"]] + 1;
            ids = ("LeanLink." <> ToString[offset] <> "." <> #)& /@ raw;
            entries = MapThread[Function[{entry, id}, Join[entry, <|"id" -> id|>]], {entries, ids}];
            existing = KeyDrop[stepHoleNames[previous, order], First[order]];
            choices = Function[entry, unpackTelescope[entry, replayCore[entry["target"], Join[existing, AssociationThread[raw, Range[Length[raw]]]]], entry["inherited"]]] /@ entries;
            expected = Function[entry, unpackTelescope[entry, replayCore[entry["target"], Join[existing, AssociationThread[raw, ids]]], entry["inherited"]]] /@ entries;
            term = replayCore[step["assignment"], Join[existing, AssociationThread[raw, Range[Length[raw]]]]];
            origin = <|
                "Kind" -> "LeanTactic",
                "Source" -> text,
                "Id" -> current["Id"],
                "Children" -> ids,
                "TacticIndex" -> offset,
                "Group" -> group,
                "Scopes" -> AssociationThread[ids, #["hidden"]& /@ entries]
            |>;
            action = refineTactic[term, choices, refineOrigin[origin]];
            state = replayAction[state, action, step["id"]];
            order = Join[raw, Rest[order]];
            after = state["CoreGoals"];
            If[ Length[after] < Length[ids] || KeyTake[Drop[after, Length[ids]], {"Id", "Case"}] =!= KeyTake[Rest[previous], {"Id", "Case"}],
                bridgeFailure["TacticGoalCount", "An assignment changed an unrelated goal.", {}]
            ];
            MapThread[
                Function[{a, b, row, child},
                    checkReplayGoal[seed, a, b, current["Context"]];
                    surplus = Length[a["Context"]] - Length[row["locals"]];
                    If[surplus > 0, AssociateTo[clear, child -> surplus]]
                ]
                ,
                {Take[after, Length[ids]], expected, entries, raw}
            ]
            ,
            {step, steps}
        ];
        If[Sort[order] =!= Sort[targetOrder], bridgeFailure["TacticGoalCount", "Some of Lean's pending goals were not accounted for.", {}]];
        Do[
            i = FirstPosition[order, id, None, {1}];
            If[! MatchQ[i, {_Integer}], bridgeFailure["TacticGoalID", "A branch to clear is absent from the open goals.", {}]];
            ordinal = First[i];
            state = trimStepGoal[selectStepGoal[state, ordinal], clear[id]];
            order = selectedFirst[order, ordinal]
            ,
            {id, Keys[clear]}
        ];
        If[ order =!= targetOrder,
            Do[
                ordinal = First[FirstPosition[order, id]];
                If[ordinal === 1, Continue[]];
                state = If[steps === {}, selectStepGoal[state, ordinal, {text, group}], selectStepGoal[state, ordinal]];
                order = selectedFirst[order, ordinal]
                ,
                {id, stepFocusOrder[order, targetOrder]}
            ]
            ,
            If[steps === {}, state = selectStepGoal[state, 1, {text, group}]]
        ];
        If[order =!= targetOrder, bridgeFailure["TacticGoalOrder", "The selected goals do not match Lean's final order.", {}]];
        verifyStepGoals[seed, state, state["CoreGoals"], response["final"], targetOrder, suspended];
        state
    ]
]

(* A macro-scoped induction hypothesis is not an ordinary local named
   "a". Keep accessibility for rename_i and case across elaborations.
   The visible telescope must match the one Lean left open. *)
stepScopes[proof_] := Block[{byID = <||>, records, decoded},
    records = Cases[proof["Tactics"], TypeTheoryTactic["Refine", _, _, "Origin" -> text_String] /; StringContainsQ[text, "\"Scopes\""] :> text];
    Do[
        decoded = Quiet[ImportString[record, "RawJSON"]];
        If[AssociationQ[decoded] && AssociationQ[decoded["Scopes"]], AssociateTo[byID, Normal[decoded["Scopes"]]]]
        ,
        {record, records}
    ];
    byID
]

stepGoalScope[goal_, byID_] := Block[{scope = Lookup[byID, goal["Id"], None], locals = goal["Context"]},
    If[! MatchQ[scope, {(True | False)...}] || Length[scope] =!= Length[locals], scope = ConstantArray[False, Length[locals]]];
    Join[goal, <|"Hidden" -> scope|>]
]

(* The type of a premise can itself contain a pending witness. Turn each
   earlier hole into a binder where its hypotheses are in scope. This is
   just a closed type for the Lean parser. The native side reinstates the
   actual shared metavariables before it runs a tactic. No earlier command
   needs to run again, even if the user has since changed the goal order. *)
stepTelescopePlan[data_, goals_] := Block[{
    open = data["Goals"],
    rows,
    sorted,
    positions,
    refs,
    dependencies,
    locals,
    binders,
    rules,
    index,
    after,
    seen,
    insert,
    closed,
    context,
    schedule,
    statements,
    layouts,
    lifted = <||>,
    pending,
    delayed,
    target,
    suffix,
    row,
    inner,
    suspended = <||>,
    holes = <||>,
    known = <||>,
    pendingHoles,
    hole
},
    If[ FreeQ[goals, _WolframInstitute`TypeTheory`PackageScope`metavariable],
        Return[
            <|
                "Types" -> (closedReplayGoal[#, Length[#["Context"]]]& /@ goals),
                "Layout" -> ConstantArray[<|"places" -> {}, "keys" -> {}, "assignable" -> False, "lifted" -> 0|>, Length[goals]],
                "Schedule" -> {},
                "Suspended" -> {},
                "Holes" -> <||>
            |>
            ,
            Block
        ]
    ];
    rows = AssociationMap[WolframInstitute`TypeTheory`PackageScope`currentGoal[data, #]&, open];
    delayed = Lookup[data, "DelayedHoles", <||>];
    pendingHoles = Complement[Catenate[assignmentDependencies /@ Values[rows]], open];
    While[pendingHoles =!= {},
        hole = First[pendingHoles];
        If[! KeyExistsQ[delayed, hole] || KeyExistsQ[known, hole], bridgeFailure["TacticDependency", "An open goal has an unknown dependency.", {}]];
        inner = delayed[hole]["Goal"];
        pending = data["Assignments"][hole];
        suffix = pending[[2]];
        row = WolframInstitute`TypeTheory`PackageScope`currentGoal[data, inner];
        If[! ListQ[suffix] || Take[Keys[row["Context"]], -Length[suffix]] =!= suffix, bridgeFailure["TacticDependency", "The local context of a lifted witness changed.", {}]];
        context = KeyDrop[row["Context"], suffix];
        target = assignmentClosure[row["Type"], KeyTake[row["Context"], suffix], "dependentFunctionType"];
        If[ MemberQ[open, inner],
            AssociateTo[rows, inner -> <|"Type" -> target, "Context" -> context|>];
            AssociateTo[lifted, inner -> Length[suffix]];
            AssociateTo[holes, inner -> hole];
            AssociateTo[known, hole -> inner]
            ,
            (* An unfinished proof under binders is an opaque function in
               the other goals. Its body may itself have several open goals. *)
            AssociateTo[rows, hole -> <|"Type" -> target, "Context" -> context|>];
            AssociateTo[suspended, hole -> <|"Context" -> Values[context], "Case" -> None, "Hidden" -> ConstantArray[False, Length[context]]|>];
            AssociateTo[holes, hole -> hole];
            AssociateTo[known, hole -> hole]
        ];
        pendingHoles = Complement[Catenate[assignmentDependencies /@ Values[rows]], open, Keys[known]]
    ];
    rows = rows /. KeyValueMap[Function[{k, id}, Construct[coreHead["metavariable"], k] -> Construct[coreHead["metavariable"], id]], known];
    open = Join[open, Keys[suspended]];
    positions = AssociationThread[open, Range[Length[open]]];
    refs = DeleteDuplicates[Catenate[assignmentDependencies /@ Values[rows]]];
    sorted = AssociationMap[assignmentOrder[rows, #]&, open];
    schedule = DeleteDuplicates[Catenate[Values[sorted]]];
    rules = Function[g, coreHead["metavariable"][g] -> coreHead["freeVariable"][-positions[g]]] /@ open;
    statements = <||>;
    layouts = <||>;
    Do[
        dependencies = Most[sorted[id]];
        context = rows[id]["Context"];
        locals = Keys[context];
        binders = <||>;
        seen = 0;
        Do[
            after = Keys[rows[g]["Context"]];
            If[! ContainsAll[locals, after], bridgeFailure["TacticDependency", "A witness refers to hypotheses outside this goal.", {}]];
            insert = Max[seen, (First[FirstPosition[locals, #]]& /@ after)];
            binders = Join[binders, KeyTake[context, Take[Drop[locals, seen], insert - seen]]];
            seen = insert;
            index = positions[g];
            AssociateTo[binders, -index -> <|"Name" -> HoldComplete["leanLinkHole"], "Type" -> rows[g]["Type"], "Binder" -> "Explicit"|>]
            ,
            {g, dependencies}
        ];
        binders = Join[binders, KeyTake[context, Drop[locals, seen]]];
        closed = assignmentClosure[rows[id]["Type"] /. rules, binders /. rules, "dependentFunctionType"];
        AssociateTo[statements, id -> closed];
        AssociateTo[
            layouts,
            id -> <|"places" -> (Max[0, -#]& /@ Keys[binders]), "keys" -> locals, "assignable" -> (MemberQ[refs, id] && ! KeyExistsQ[suspended, id]), "lifted" -> Lookup[lifted, id, 0]|>
        ]
        ,
        {id, open}
    ];
    <|"Types" -> Values[statements], "Layout" -> Values[layouts], "Schedule" -> Lookup[positions, schedule], "Suspended" -> Values[suspended], "Holes" -> KeyMap[positions, holes]|>
]

(* Ordinary TypeTheory readback substitutes the value of a let. Lean's
   extract_lets and lift_lets also need lets inside applications, domains
   and lambda bodies. Open only paths to these binders. Read back the
   remaining subterms with their usual explicit arguments and levels. *)
stepTelescopeText[env_, term_, scope_ : <||>, context_ : <||>] := Block[{head = Head[term], spine, fn, id, key, name, prefix, domain, value, binder, kind, body, nested},
    If[FreeQ[term, _WolframInstitute`TypeTheory`PackageScope`localDefinition], Return[assignmentCoreText[env, term, scope, context], Block]];
    If[ head === coreHead["application"],
        spine = WolframInstitute`TypeTheory`PackageScope`applicationSpine[term];
        fn = stepTelescopeText[env, First[spine], scope, context];
        (* (@Eq) resumes implicit insertion before the type argument.
           Keep the @ and all arguments in the same application. *)
        If[Head[First[spine]] === coreHead["constantReference"] && StringStartsQ[fn, "(@"] && StringEndsQ[fn, ")"], fn = StringTake[fn, {2, -2}]];
        Return[explicitApplication[fn, StringJoin[(" (" <> stepTelescopeText[env, #, scope, context] <> ")")& /@ Last[spine]], scope], Block]
    ];
    If[head === coreHead["projection"], Return["(" <> stepTelescopeText[env, term[[3]], scope, context] <> ")." <> IntegerString[term[[2]] + 1], Block]];
    If[! MemberQ[coreHead /@ {"dependentFunctionType", "lambdaAbstraction", "localDefinition"}, head], bridgeFailure["TacticStatement", "Cannot recover a let inside this goal.", {}]];
    id = WolframInstitute`TypeTheory`PackageScope`freshFreeVariable[];
    name = "leanLinkLocal" <> IntegerString[Length[context] + 1];
    key = HoldComplete @@ {name};
    domain = term[[2]];
    prefix = name <> " : " <> stepTelescopeText[env, domain, scope, context];
    If[ head === coreHead["localDefinition"],
        value = term[[3]];
        body = term[[4]];
        prefix = "(let " <> prefix <> " := " <> stepTelescopeText[env, value, scope, context] <> "; ";
        nested = WolframInstitute`TypeTheory`PackageScope`extendLocalDefinition[context, id, key, domain, value]
        ,
        body = term[[3]];
        binder = term[[4]];
        kind = Replace[binder, {s_String, _} :> s];
        prefix = If[head === coreHead["lambdaAbstraction"], "(@fun " <> bracketed[kind, prefix] <> " => ", "(" <> bracketed[kind, prefix] <> " -> "];
        nested = WolframInstitute`TypeTheory`PackageScope`extendContext[context, id, key, domain, binder]
    ];
    body = WolframInstitute`TypeTheory`PackageScope`instantiateBoundVariable[body, coreHead["freeVariable"][id]];
    prefix <> stepTelescopeText[env, body, Append[scope, key -> name], nested] <> ")"
]

Options[applyLeanStep] = {"LeanEnvironment" -> None, "Include" -> {}}

applyLeanStep[proof_TypeTheoryProof, tactic_LeanTactic, OptionsPattern[]] := catchBridgeFailure @ Block[
    {data = tacticProofData[proof], goals, plan, headers, preamble, text, context = OptionValue["LeanEnvironment"], request, support, result, aliases = <||>, $goalAliases, $interactiveHeader = True}
    ,
    If[! MemberQ[proof["Properties"], "CoreGoals"], bridgeFailure["RefineUnavailable", "Interactive Lean steps require TypeTheory with Refine and CoreGoals.", {}]];
    If[! MatchQ[context, None | _LeanEnvironment], bridgeFailure["InvalidLeanEnvironment", "Give a live Lean environment or None.", {}]];
    goals = proof["CoreGoals"];
    If[! MatchQ[goals, {_Association, ___}], bridgeFailure["NoOpenGoal", "This proof has no open goal.", {}]];
    plan = stepTelescopePlan[data, goals];
    With[{scopes = stepScopes[proof]},
        goals = stepGoalScope[#, scopes]& /@ goals
    ];
    text = tacticSource[tactic];
    If[! StringQ[text] || StringTrim[text] === "", bridgeFailure["LeanTacticSyntax", "Supply a Lean tactic.", {}]];
    text = StringTrim[text];
    data["Included"] = goalIncludes[data["Environment"], OptionValue["Include"]];
    headers = Table[
        data["Statement"] = type;
        With[{header = goalHeader[data, "TypeTheory.LeanLinkGoalProbe"]},
            aliases = Join[aliases, $goalAliases];
            header
        ]
        ,
        {type, plan["Types"]}
    ];
    $goalAliases = aliases;
    preamble = StringRiffle[DeleteDuplicates[Catenate[StringSplit[#["Preamble"], "\n\n"]& /@ headers]], "\n\n"];
    request = <|
        "tactic" -> text
        ,
        "schedule" -> plan["Schedule"]
        ,
        "visible" -> Length[goals]
        ,
        "levels" -> (identifierBase /@ data["UniverseParameters"])
        ,
        "scopes"
        -> MapThread[
            Function[{header, goal, layout},
                Join[
                    layout,
                    <|
                        "type" -> header["Type"],
                        "locals" -> (identifierBase[#["Name"]]& /@ goal["Context"]),
                        "hidden" -> goal["Hidden"],
                        "tag" -> Replace[goal["Case"], {HoldComplete[s_String] :> s, _ -> ""}]
                    |>
                ]
            ]
            ,
            {headers, Join[goals, plan["Suspended"]], plan["Layout"]}
        ]
    |>;
    result = If[ StringContainsQ[preamble, "\n"],
        support = compileGoal[context, preamble <> "\n"];
        If[! MatchQ[support, _LeanEnvironment], bridgeFailure["TacticPremises", "Lean rejected the goal's declarations.", {}]];
        WithCleanup[commitLeanStep[proof, goals, text, extractHandle[support], request, plan], LeanFreeEnvironment[support]]
        ,
        commitLeanStep[proof, goals, text, stepHandle[context], request, plan]
    ];
    rememberStepEnvironment[proof["Environment"], result["Environment"]];
    rememberStep[result, text, context, Length[proof["Tactics"]]]
]

(* Dispatch only the two tactic heads. Stop at the original failure, even
   when a later item would also be invalid or could close the old goal. *)
applyLeanSteps[proof_TypeTheoryProof, steps_List, options___Rule] := catchBridgeFailure @ Block[{state = proof},
    Do[
        state = Switch[ step,
            _String,
                applyLeanStep[state, LeanTactic[step], options]
            ,
            LeanTactic[_String, ___],
                applyLeanStep[state, step, options]
            ,
            LeanTactic[_List],
                applyLeanSteps[state, First[step], options]
            ,
            _TypeTheoryTactic,
                step[state]
            ,
            _,
                bridgeFailure["LeanTacticSyntax", "Supply a string, a LeanTactic or a TypeTheoryTactic at each step.", {}]
        ];
        If[FailureQ[state], Return[state, Block]];
        If[! MatchQ[state, _TypeTheoryProof], bridgeFailure["TacticStepRejected", "The tactic did not produce a proof state.", {}]]
        ,
        {step, steps}
    ];
    state
]

(* A large reflective tactic can add thousands of Lean declarations.
   Keep the last checked prefix for the next goal or for a declaration
   immediately after it. The imported constants are already in Lean.
   Never delaborate their proof bodies to recover a user's one theorem. *)
$stepEnvironment = None

rememberStepEnvironment[before_, after_] := Block[{original = before},
    If[MatchQ[$stepEnvironment, {_, before}], original = First[$stepEnvironment]];
    $stepEnvironment = If[Length[after] <= 20000, {original, after}, None]
]

(* Reuse requires equality of every existing record in declaration order,
   including proof data, plus the same rules and natural registrations.
   No proposed theorem is among the premises of the checked prefix. *)
liveStepPrefix[env_, name_] := Block[{original, seed, keys, earlier, added, key = HoldComplete[name]},
    If[! MatchQ[$stepEnvironment, {_TypeTheoryEnvironment, _TypeTheoryEnvironment}], Return[None, Block]];
    {original, seed} = $stepEnvironment;
    If[Length[env] =!= Length[seed] + 1, Return[None, Block]];
    earlier = WolframInstitute`TypeTheory`PackageScope`environmentNames[seed];
    keys = WolframInstitute`TypeTheory`PackageScope`environmentNames[env];
    If[keys =!= Append[earlier, key] || Information[seed, "Rules"] =!= Information[env, "Rules"] || Information[seed, "NaturalNumbers"] =!= Information[env, "NaturalNumbers"], Return[None, Block]];
    added = Drop[earlier, Length[original]];
    If[! AllTrue[added, leanSideQ], Return[None, Block]];
    If[! AllTrue[earlier, WolframInstitute`TypeTheory`PackageScope`constantRecord[env, #] === WolframInstitute`TypeTheory`PackageScope`constantRecord[seed, #]&], Return[None, Block]];
    <|"Seed" -> seed, "Base" -> original, "Key" -> key|>
]

(* For a goal on a raw Lean import the original declarations are in the
   Lean environment. Do not read back thousands of proof terms to print
   the one theorem just proved. A prefix with local scripts still needs
   those declarations, so use the ordinary dependency walk there. *)
stepBaseDeclarations[base_] := If[ TrueQ[$rawTacticImport] &&
    AllTrue[WolframInstitute`TypeTheory`PackageScope`environmentNames[base], Function[key, ! KeyExistsQ[WolframInstitute`TypeTheory`PackageScope`constantRecord[base, key], "Tactics"]]],
    {}
    ,
    Normal[base]
]

(* Text from an archived Origin is data. Only an action actually issued
   here under this statement and import handle may supply Lean syntax.
   Otherwise the normal checked assignment printer is used. *)
$issuedSteps = <||>

stepContextKey[None] := None

stepContextKey[env_LeanEnvironment] := extractHandle[env]

stepSourceKey[action_, type_, levels_, handle_] := Hash[{action, type, levels, handle}, "SHA256", "HexString"]

rememberStep[result_, text_, context_, n_] := Block[{data = tacticProofData[result], key, issued, offset},
    issued = Drop[result["Tactics"], n];
    offset = FirstPosition[issued, TypeTheoryTactic["Refine", __], None, {1}];
    If[offset === None && issued =!= {} && AllTrue[issued, MatchQ[#, TypeTheoryTactic["Focus", __]]&], offset = {1}];
    If[ StringLength[text] <= 2^15 && MatchQ[offset, {_Integer}],
        key = stepSourceKey[issued[[First[offset]]], data["Statement"], data["UniverseParameters"], stepContextKey[context]];
        KeyDropFrom[$issuedSteps, key];
        AssociateTo[$issuedSteps, key -> {text, First[offset], Length[issued], Hash[issued, "SHA256"]}];
        If[Length[$issuedSteps] > 256, $issuedSteps = Rest[$issuedSteps]]
    ];
    result
]

issuedScript[key_, script_] := Block[{record, handle, commands = script, found, text, offset, count, hash, position, span},
    If[! AnyTrue[script, MatchQ[#, TypeTheoryTactic["Refine" | "Focus", __]]&], Return[script, Block]];
    record = WolframInstitute`TypeTheory`PackageScope`constantRecord[$environment, key];
    handle = stepContextKey[$exportTacticContext];
    Do[
        If[! MatchQ[commands[[i]], TypeTheoryTactic["Refine" | "Focus", __]], Continue[]];
        found = Lookup[$issuedSteps, stepSourceKey[script[[i]], record["Type"], record["UniverseParameters"], handle], None];
        If[found === None, Continue[]];
        {text, offset, count, hash} = found;
        position = i - offset + 1;
        If[position < 1 || position + count - 1 > Length[script], Continue[]];
        span = Range[position, position + count - 1];
        If[Hash[commands[[span]], "SHA256"] === hash, commands[[span]] = Prepend[ConstantArray[issuedCommand[""], count - 1], issuedCommand[text]]]
        ,
        {i, Length[script]}
    ];
    commands
]

supportedExportTacticQ[issuedCommand[_String]] := True

leanTacticLine[issuedCommand[source_String], scope_Association] := {source, scope}

(* A live LeanState can be moved to TypeTheory without running the tactics
   a second time. Check every transition along its own branch of the proof
   tree. Compare the rendered goals only to identify a stale state. The
   actual checks use closed telescopes and typed assignments from Lean. *)
$stateStepFn := With[{fn = Quiet[LibraryFunctionLoad[$ShimLib, "leanlink_wl_state_step", {Integer, Integer, Integer}, {Integer, 1}]]},
    If[MatchQ[fn, _LibraryFunction], $stateStepFn = fn, $Failed]
]

stateResponse[handle_, id_, mode_] := Block[{fn = $stateStepFn, result},
    If[! liveEnvironmentQ[handle] || ! IntegerQ[id] || id <= 0, bridgeFailure["NoHandle", "Supply a live Lean proof state.", {}]];
    If[! MatchQ[fn, _LibraryFunction], bridgeFailure["TacticStepUnavailable", "The installed LeanLink library does not support proof state transfer.", {}]];
    result = Quiet[decodeWXF[fn[handle, id, mode]]];
    If[ ! AssociationQ[result] || ! TrueQ[result["ok"]] || ! AssociationQ[result["value"]],
        bridgeFailure["LeanStateTransfer", "Lean could not read the recorded proof state. `1`", {If[AssociationQ[result], result["error"], "Invalid response from the Lean kernel."]}]
    ];
    result["value"]
]

storedStatePath[state : LeanState[data_Association]] := Block[{handle = Lookup[data, "_Handle", None], info, commands},
    info = stateResponse[handle, state["StateId"], 0];
    commands = LeanTactic /@ (#["source"]& /@ info["path"]);
    If[ state["Theorem"] =!= info["name"]
    || state["GoalCount"] =!= Length[info["goals"]]
    || state["Goals"] =!= (LeanGoal /@ info["goals"])
    || state["Tactics"] =!= commands
    || (state["Complete"] && state["Axioms"] =!= info["axioms"]),
        bridgeFailure["LeanStateMismatch", "The theorem, goals or commands differ from the live proof state.", {}]
    ];
    Append[info, "Handle" -> handle]
]

initialStateProof[path_, base_] := With[{opened = statementGoals[path["Handle"], {path["name"]}, base]},
    If[FailureQ[opened], Throw[opened, $bridgeTag]];
    opened[path["name"]]
]

(* A function witness can still be in use after a tactic has replaced
   its body with several subgoals. Match it by the original Lean id in
   the Refine label, even when it no longer has a visible position. *)
savedStepHoles[data_] := Block[{ids = stepDelayedIds[data], labels, keys},
    If[ids === {}, Return[<||>, Block]];
    labels = Lookup[data["Metavariables"][data["DelayedHoles"][#]["Goal"]], "Label", None]& /@ ids;
    If[! AllTrue[labels, StringQ[#] && StringMatchQ[#, "LeanLink." ~~ DigitCharacter.. ~~ "." ~~ __]&], bridgeFailure["TacticDependency", "A lifted witness has no recorded Lean id.", {}]];
    keys = StringReplace[labels, StartOfString ~~ "LeanLink." ~~ DigitCharacter.. ~~ "." -> ""];
    If[! DuplicateFreeQ[keys], bridgeFailure["TacticDependency", "A lifted witness has more than one assignment.", {}]];
    AssociationThread[keys, ids]
]

transferStateStep[proof_, entry_, path_] := Block[{handle = path["Handle"], text = entry["source"], data = tacticProofData[proof], request = KeyTake[path, "levels"], goals = proof["CoreGoals"], transferred, $goalAliases = <||>},
    If[! MatchQ[goals, {_Association, ___}], bridgeFailure["TacticGoalCount", "The saved proof continues past its last open goal.", {}]];
    transferred = commitStepResponse[proof, goals, text, handle, request, <|"Holes" -> savedStepHoles[data]|>, stateResponse[handle, entry["id"], 1]];
    rememberStepEnvironment[data["Environment"], transferred["Environment"]];
    rememberStep[transferred, text, LeanEnvironment[<|"_Handle" -> handle|>], Length[data["Tactics"]]]
]

LeanToTypeTheory[state_LeanState, OptionsPattern[{"Environment" -> Automatic}]] := catchBridgeFailure @ Block[{path = storedStatePath[state], initial, proof, cases},
    initial = initialStateProof[path, OptionValue["Environment"]];
    If[path["path"] === {}, Return[initial, Block]];
    If[ ! MemberQ[initial["Properties"], "CoreGoals"],
        bridgeFailure["RefineUnavailable", "Transferring live steps requires TypeTheory with Refine and CoreGoals. For a completed proof use LeanTacticReplay[state].", {}]
    ];
    proof = Fold[transferStateStep[#1, #2, path]&, initial, path["path"]];
    cases = Replace[#["Case"]& /@ proof["CoreGoals"], HoldComplete[tag_String] :> tag, {1}];
    If[Length[proof["Goals"]] =!= state["GoalCount"] || cases =!= (#["Case"]& /@ state["Goals"]), bridgeFailure["TacticGoalMismatch", "The checked case order differs from Lean's proof state.", {}]];
    proof
]

LeanTacticsToTypeTheory[state_LeanState, opts : OptionsPattern[{"Environment" -> Automatic}]] := Replace[LeanToTypeTheory[state, opts], result_TypeTheoryProof :> result["Tactics"]]

(* Unlike the transfer above, replay explicitly asks Lean to elaborate
   the complete script under a new name. The original answer and every
   declaration that uses it are excluded from the checked dependencies. *)
LeanTacticReplay[state_LeanState, OptionsPattern[{"Name" -> "TypeTheory.LeanLinkGoal", "Environment" -> Automatic, Method -> Automatic}]] := catchBridgeFailure @
    Block[{path = storedStatePath[state], proof, lean},
        If[! state["Complete"], bridgeFailure["ProofIncomplete", "Close the remaining goals or use LeanToTypeTheory[state] to continue the proof.", {}]];
        proof = initialStateProof[path, OptionValue["Environment"]];
        lean = LeanEnvironment[<|"_Handle" -> path["Handle"]|>];
        LeanTacticReplay[proof, LeanTactic[state["Tactics"]], "Name" -> OptionValue["Name"], "LeanEnvironment" -> lean, Method -> OptionValue[Method]]
    ]
