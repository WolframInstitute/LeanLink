(* ::Package:: *)

(* Some TypeTheory tactics are search procedures or manipulate several
   hypotheses at once. Run the recorded tactics again without the theorem,
   then emit each of the assignments they actually made. A child's proof
   is a local function over its hypotheses. This also handles a child that
   solves two occurrences of the same hole. *)

tacticPrefixEnvironment[key_] := Block[{prelude = TypeTheoryEnvironment["Prelude"], library, seed, declarations},
    If[AssociationQ[$exportPrefix] && key === $exportPrefix["Key"], Return[$exportPrefix["Seed"], Block]];
    declarations = TakeWhile[$exportDeclarations, declarationKey[#] =!= key&];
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

assignmentCoreText[env_, term_, scope_, context_ : <||>] := Block[{WolframInstitute`TypeTheory`PackageScope`$exactReadBack = True, held},
    held = WolframInstitute`TypeTheory`PackageScope`heldFromSyntax[WolframInstitute`TypeTheory`PackageScope`delaborate[env, context, term]];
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

(* The generated Boolean-equality axiom of a native decision belongs to
   the original elaboration and is absent on a fresh import. Recompute the
   decision on the checked proposition. No archived Origin string supplies
   syntax, and the fresh assumptions must match the old ones by type. *)
$stepDecisionName = RegularExpression["(LeanLinkStep\\.request|LeanLinkState\\.step)[0-9]+\\._native\\.(native_decide|decide|bv_decide)\\.ax_[0-9_]+"]

certificateAssumptionQ[name_String] := StringMatchQ[name, $stepDecisionName] && StringContainsQ[name, ".bv_decide."]

applicationText[HoldComplete["of_decide_eq_true"], {proposition_, _, HoldComplete[assumption_String]}, scope_Association] /; TrueQ[$renderStepDecisions] && StringMatchQ[assumption, $stepDecisionName] := "(show " <> heldLeanText[proposition, scope] <> " from by " <> If[StringContainsQ[assumption, ".native_decide."], "native_decide", "decide +native"] <> ")"

sameDecisionTypesQ[expected_, actual_] := Block[{remaining = actual, i},
    If[Length[expected] =!= Length[actual], Return[False, Block]];
    Do[
        i = SelectFirst[Range[Length[remaining]], replayEqualQ[$environment, type, remaining[[#]]]&, None];
        If[i === None, Return[False, Block]];
        remaining = Delete[remaining, i]
        ,
        {type, expected}
    ];
    remaining === {}
]

(* A decision procedure can pass its inputs through generated definitions
   such as a bit-vector expression and its certificate. Their names are
   fresh too. Compare the assumptions with those inputs written out. *)
storedDecisionType[environment_, axiom_String] := With[{reference = WolframInstitute`TypeTheory`PackageScope`constantReference},
    WolframInstitute`TypeTheory`PackageScope`constantRecord[environment, HoldComplete[axiom]]["Type"] /.
        KeyValueMap[Function[{name, value}, Verbatim[reference[HoldComplete[name], {}]] -> value], decisionValues[environment, reference[HoldComplete[axiom], {}]]]
]

freshDecisionType[axiom_String] := With[{reference = WolframInstitute`TypeTheory`PackageScope`constantReference, prefix = First[StringSplit[axiom, "._native.", 2]] <> ".", type = fieldTerm[axiom, "Type"]},
    type /. (
        Function[name,
            Verbatim[reference[HoldComplete[name], {}]] -> fieldTerm[name, "Term"]
        ] /@ DeleteDuplicates[Cases[type, reference[HoldComplete[name_String], {}] /; StringStartsQ[name, prefix] :> name, {0, Infinity}]]
    )
]

(* The TypeTheory closure includes registrations for primitive operations.
   All other assumptions must come from the original proof. Generated
   decision axioms have fresh names on each elaboration, so compare those
   by type. This includes assumptions reached through an earlier theorem. *)
checkStepDecisions[compiled_, key_, axioms_, needed_] := Block[{term, closure, names, original, allowed, actual, types, fresh, $goalAliases},
    term = Construct[TypeTheoryTerm, First[key], $environment];
    closure = TypeTheoryAxiomClosure[term];
    If[! AssociationQ[closure] || Information[term, "Holes"] =!= <||>, bridgeFailure["LeanTacticExportCheck", "Cannot establish the assumptions of `1`.", {First[key]}]];
    names = HoldComplete /@ Keys[Select[closure, # =!= "Registration"&]];
    original = Select[names, MatchQ[#, HoldComplete[n_String] /; StringMatchQ[n, $stepDecisionName]]&];
    allowed = leanName /@ Complement[names, original];
    actual = Complement[axioms, allowed];
    If[actual === {} && original === {}, Return[Null, Block]];
    If[ original === {} || ! AllTrue[actual, StringContainsQ[#, "._native." ~~ ("native_decide." | "decide." | "bv_decide.")]&],
        bridgeFailure["LeanTacticExportCheck", "The Lean proof of `1` introduced additional assumptions `2`.", {First[key], actual}]
    ];
    $goalAliases = goalExportNames[needed, TypeTheoryEnvironment["Prelude"]];
    types = Function[name, storedDecisionType[$environment, First[name]]] /@ original;
    fresh = withImportState[extractHandle[compiled], freshDecisionType /@ actual];
    If[! sameDecisionTypesQ[types, fresh], bridgeFailure["TacticDecisionChanged", "The native decisions for `1` have different computation assumptions.", {First[key]}]]
]

renderTacticAssignments[data_, labels_] := Block[{$renderStepDecisions = True, assignments, goals, order, references = <||>, scope = <||>, lines, current, local, context, name, statement, term, step, action, note, part},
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
        (* A bit-vector decision assumes the check of a solver certificate.
           Only the original command gives that assumption again. *)
        If[ ! FreeQ[term, HoldComplete[_String ? certificateAssumptionQ]],
            bridgeFailure["LeanTacticCertificate", "Step `1` assumes the check of a bit-vector certificate. Give the original Lean command to reissue it.", {step}]
        ];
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

(* A tactic elaborator may resolve terms using the enclosing term's
   local context. An interactive step starts in that context, whereas
   an intro in one large by block changes only the goal. If Lean rejects
   the flat script, let the last command elaborate inside the goal where
   it ran. Never introduce a second block for a multi-goal command. *)
terminalCommand[states_, script_] := Block[{position, before, text},
    position = Length[script];
    While[position > 0 && script[[position]] === issuedCommand[""], position--];
    If[position <= 1 || ! MatchQ[script[[position]], issuedCommand[_String]], Return[script, Block]];
    before = tacticProofData[states[[position]]];
    If[Length[before["Goals"]] =!= 1 || Length[before["Metavariables"][First[before["Goals"]]]["Context"]] === 0, Return[script, Block]];
    $canNestCommand = True;
    If[! TrueQ[$nestCommand], Return[script, Block]];
    text = First[script[[position]]];
    ReplacePart[script, position -> issuedCommand["exact (by\n  " <> StringReplace[text, "\n" -> "\n  "] <> "\n)"]]
]

(* Always rerun the recorded tactics with the target absent. Prefer the
   familiar Lean commands when the script has that form. More general
   scripts export the checked assignments from exactly the same run. *)
tacticScriptText[key_, tactics_] := Block[{direct, data, labels, states, text, authored = issuedScript[key, tactics]},
    direct = ! TrueQ[$assignmentSyntax] && AllTrue[authored, supportedExportTacticQ];
    If[! KeyExistsQ[$exportProofStates, key], AssociateTo[$exportProofStates, key -> assignmentState[key, tactics, direct]]];
    {data, labels, states} = $exportProofStates[key];
    If[ direct,
        text = catchBridgeFailure[renderLeanTactics[states, terminalCommand[states, authored]]];
        If[StringQ[text], Return[text, Block]];
        If[! MatchQ[text, Failure["UnsupportedTacticArgument" | "UnsupportedTypeTheoryTactic", _]], Throw[text, $bridgeTag]]
    ];
    renderTacticAssignments[data, labels]
]
