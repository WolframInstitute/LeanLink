(* ::Package:: *)

(* Some TypeTheory tactics are search procedures or manipulate several
   hypotheses at once. Run the recorded tactics again without the theorem,
   then emit each of the assignments they actually made. A child's proof
   is a local function over its hypotheses. This also handles a child that
   solves two occurrences of the same hole. *)

tacticPrefixEnvironment[key_] := Block[{prelude = TypeTheoryEnvironment["Prelude"], library, seed, declarations},
    declarations = TakeWhile[Normal[$environment], declarationKey[#] =!= key&];
    library = Normal[prelude];
    If[ Length[declarations] >= Length[library] && Take[declarations, Length[library]] === library,
        seed = prelude;
        declarations = Drop[declarations, Length[library]]
        ,
        seed = TypeTheoryEnvironment[]
    ];
    If[declarations =!= {}, seed = TypeTheoryEnvironment[seed, declarations, Sequence @@ batchOptions[]]];
    If[! MatchQ[seed, TypeTheoryEnvironment[_Symbol]] || KeyExistsQ[seed, First[key]], bridgeFailure["TacticExportSeed", "Could not reconstruct the declarations before `1`.", {HoldForm @@ key}]];
    seed
]

assignmentTacticName[TypeTheoryTactic[Automatic, ___]] := "Automatic"

assignmentTacticName[TypeTheoryTactic[name_String, ___]] /; StringMatchQ[name, LetterCharacter..] && name =!= "Hole" := name

assignmentTacticName[other_] := bridgeFailure["UnsupportedTypeTheoryTactic", "Cannot replay `1`.", {other}]

assignmentState[key_, script_, keepStates_] := Block[{seed = tacticPrefixEnvironment[key], original, proof, action, next, assigned = <||>, data, label, old = {}, added, result, states = CreateDataStructure["DynamicArray"]},
    original = WolframInstitute`TypeTheory`PackageScope`constantRecord[$environment, key];
    proof = WolframInstitute`TypeTheory`PackageScope`newProofState[seed, original["Type"], original["UniverseParameters"]];
    If[keepStates, states["Append", proof]];
    Do[
        action = script[[i]];
        label = assignmentTacticName[action];
        next = action[proof];
        If[MatchQ[next, Failure["UnknownTactic", _]], bridgeFailure["UnsupportedTypeTheoryTactic", "TypeTheory does not know `1`.", {label}]];
        If[! MatchQ[next, TypeTheoryProof[_Association]], bridgeFailure["TacticExportReplay", "Step `1` (`2`) failed on replay.", {i, label}]];
        proof = next;
        If[keepStates, states["Append", proof]];
        data = tacticProofData[proof];
        added = Complement[Keys[data["Assignments"]], old];
        Scan[Function[id, AssociateTo[assigned, id -> {i, label}]], added];
        old = Keys[data["Assignments"]]
        ,
        {i, Length[script]}
    ];
    If[data["Goals"] =!= {} || Lookup[data, "Holes", <||>] =!= <||>, bridgeFailure["TacticExportReplay", "The recorded TypeTheory tactics leave open goals.", {}]];
    result = TypeTheoryEnvironment[seed, {Construct[TypeTheoryTheorem, First[key], proof]}, Sequence @@ batchOptions[]];
    If[ ! MatchQ[result, TypeTheoryEnvironment[_Symbol]] || ! KeyExistsQ[result, First[key]],
        bridgeFailure["TacticExportReplay", "The reconstructed proof did not check under the theorem's original statement.", {}]
    ];
    {data, assigned, Normal[states]}
]

assignmentCoreText[env_, term_, scope_] := Block[{WolframInstitute`TypeTheory`PackageScope`$exactReadBack = True, held},
    held = WolframInstitute`TypeTheory`PackageScope`heldFromSyntax[WolframInstitute`TypeTheory`PackageScope`delaborate[env, <||>, term]];
    heldLeanText[held, scope]
]

assignmentClosure[term_, context_, head_] := Fold[
    Function[{body, id}, closeReplayBinder[WolframInstitute`TypeTheory`PackageScope`abstractFreeVariable[body, id], context[id], head]],
    term,
    Reverse[Keys[context]]
]

assignmentCall[name_, context_] := WolframInstitute`TypeTheory`PackageScope`makeApplication[
    WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[name], {}],
    WolframInstitute`TypeTheory`PackageScope`freeVariable /@ Keys[Select[context, ! KeyExistsQ[#, "Value"]&]]
]

assignmentDependencies[term_] := DeleteDuplicates[Cases[term, WolframInstitute`TypeTheory`PackageScope`metavariable[id_] :> id, {0, Infinity}]]

(* Visit auxiliary assignments too. A lifted Refine hole, for example,
   points to the actual child goal through a delayed abstraction. *)
assignmentOrder[assignments_, root_] := Block[{pending = {root}, active = <||>, seen = <||>, id, children, order = CreateDataStructure["DynamicArray"]},
    While[pending =!= {},
        id = First[pending];
        If[ KeyExistsQ[seen, id],
            pending = Rest[pending];
            Continue[]
        ];
        If[! KeyExistsQ[assignments, id], bridgeFailure["TacticExportReplay", "Missing goal assignment.", {}]];
        children = Select[assignmentDependencies[assignments[id]], ! KeyExistsQ[seen, #]&];
        If[ children === {},
            order["Append", id];
            AssociateTo[seen, id -> True];
            pending = Rest[pending]
            ,
            If[KeyExistsQ[active, id], bridgeFailure["TacticExportReplay", "Circular assignment.", {}]];
            AssociateTo[active, id -> True];
            pending = Join[children, pending]
        ]
    ];
    Normal[order]
]

renderTacticAssignments[data_, labels_] := Block[{assignments, goals, order, references = <||>, scope = <||>, lines, current, local, context, name, statement, term, step, action, note, part},
    goals = data["Metavariables"];
    assignments = data["Assignments"];
    order = Select[assignmentOrder[assignments, data["Root"]], KeyExistsQ[goals, #]&];
    lines = CreateDataStructure["DynamicArray"];
    Do[
        current = WolframInstitute`TypeTheory`PackageScope`currentGoal[data, id];
        context = current["Context"];
        local = Append[data, "Assignments" -> Join[assignments, references]];
        term = WolframInstitute`TypeTheory`PackageScope`instantiateProofTerm[local, assignments[id]];
        statement = assignmentClosure[current["Type"], context, "dependentFunctionType"];
        term = assignmentClosure[term, context, "lambdaAbstraction"];
        {step, action} = labels[id];
        note = "  -- TypeTheory step " <> ToString[step] <> "  " <> action;
        part = assignmentCoreText[data["Environment"], term, scope];
        lines["Append", note];
        If[ id === data["Root"],
            lines["Append", "  exact " <> part]
            ,
            name = "leanLinkGoal" <> ToString[Length[references] + 1];
            lines["Append", "  let " <> name <> " : " <> assignmentCoreText[data["Environment"], statement, scope] <> " := by\n    exact " <> part];
            With[{symbol = name},
                AssociateTo[scope, HoldComplete[symbol] -> ("@" <> symbol)]
            ]
        ];
        If[id =!= data["Root"], AssociateTo[references, id -> assignmentCall[name, context]]]
        ,
        {id, order}
    ];
    StringRiffle[Normal[lines], "\n"]
]

(* Always rerun the recorded tactics with the target absent. Prefer the
   familiar Lean commands when the script has that form. More general
   scripts export the checked assignments from exactly the same run. *)
tacticScriptText[key_, tactics_] := Block[{direct, data, labels, states, text},
    direct = ! TrueQ[$assignmentSyntax] && AllTrue[tactics, supportedExportTacticQ] && Count[tactics, TypeTheoryTactic["Induction", ___]] <= 1;
    If[! KeyExistsQ[$exportProofStates, key], AssociateTo[$exportProofStates, key -> assignmentState[key, tactics, direct]]];
    {data, labels, states} = $exportProofStates[key];
    If[ direct,
        text = catchBridgeFailure[renderLeanTactics[states, tactics]];
        If[StringQ[text], Return[text, Block]];
        If[! MatchQ[text, Failure["UnsupportedTacticArgument" | "UnsupportedTypeTheoryTactic", _]], Throw[text, $bridgeTag]]
    ];
    renderTacticAssignments[data, labels]
]
