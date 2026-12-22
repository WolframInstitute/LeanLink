(* ::Package:: *)

(* TypeTheoryTranslation.wl -- translating between Lean and the WolframInstitute/TypeTheory proof engine.

   From Lean: LeanToTypeTheory collects a constant's dependency cone through the native environment,
   orders it so each constant comes after the ones it mentions, and writes each constant as a TypeTheory
   declaration whose terms are TypeTheory's core terms, which share their subterms as Lean's do. With a
   TypeTheory before 0.11, the terms are exact surface syntax instead: every application is
   Construct[f, arguments...], so TypeTheory fills in no implicit argument, and every universe level is
   given with Subscript. Lean names stay strings; the recursor X.rec is TypeTheory's
   InductiveRecursor["X"], which TypeTheory generates itself and the bridge then compares with Lean's.
   TypeTheory's kernel checks every declaration again.

   To Lean: TypeTheoryToLean reads declarations back from a TypeTheory environment exactly (Normal) and
   prints them as Lean source with every application explicit (@f a b). Constants that came from Lean
   keep their names, the constants of TypeTheory's prelude that Lean has in Init are written as Lean's,
   and every other constant is declared under the namespace TypeTheory.

   LeanLink's records do not carry a constant's universe parameters, so they are read from Lean: the
   constant is type-checked at placeholder levels until the number of levels is right, and
   where the placeholders occur in the result names the parameters in order. *)

BeginPackage["Wolfram`LeanLink`", {"WolframInstitute`TypeTheory`"}];

Begin["`Private`"];

Clear[LeanToTypeTheory, TypeTheoryToLean, LeanTacticsToTypeTheory, LeanTacticReplay]

Get[FileNameJoin[{DirectoryName[$InputFileName], "TypeTheoryTactics.wl"}]]

Get[FileNameJoin[{DirectoryName[$InputFileName], "TacticReplay.wl"}]]

Get[FileNameJoin[{DirectoryName[$InputFileName], "TacticNames.wl"}]]

Get[FileNameJoin[{DirectoryName[$InputFileName], "TacticAssignments.wl"}]]

Get[FileNameJoin[{DirectoryName[$InputFileName], "TacticGoals.wl"}]]

Get[FileNameJoin[{DirectoryName[$InputFileName], "TacticStep.wl"}]]

(* === Failures === *)

bridgeFailure[tag_String, template_String, parameters_List] := Throw[Failure[tag, <|"MessageTemplate" -> template, "MessageParameters" -> parameters|>], $bridgeTag]

SetAttributes[catchBridgeFailure, HoldFirst]

catchBridgeFailure[expr_] := Catch[expr, $bridgeTag]

(* ============================================================================ *)
(* From Lean                                                                    *)
(* ============================================================================ *)

Options[LeanToTypeTheory] = Join[{"ProofStyle" -> "Terms"}, Options[LeanTacticReplay]]

LeanToTypeTheory[term : LeanTerm[data_Association], opts : OptionsPattern[]] := Block[{handle = Lookup[data, "_Handle", None]},
    If[OptionValue["ProofStyle"] =!= "Terms" && IntegerQ[handle], Return[LeanToTypeTheory[LeanEnvironment[<|"_Handle" -> handle, data["Name"] -> term|>], data["Name"], opts], Block]];
    If[ IntegerQ[handle],
        importConstants[handle, {data["Name"]}, OptionValue["Environment"]],
        Failure["NoHandle", <|"MessageTemplate" -> "`1` was not imported from a Lean environment.", "MessageParameters" -> {data["Name"]}|>]
    ]
]

LeanToTypeTheory[env_LeanEnvironment, name_String, opts : OptionsPattern[]] := With[{result = LeanToTypeTheory[env, {name}, opts]},
    If[OptionValue["ProofStyle"] === "Goal" && AssociationQ[result], result[name], result]
]

LeanToTypeTheory[env_LeanEnvironment, names : {__String}, opts : OptionsPattern[]] := Block[{handle = extractHandle[env], $environmentTerms = First[env]},
    If[OptionValue["ProofStyle"] === "Goal", Return[statementGoals[handle, names, OptionValue["Environment"]], Block]];
    If[ OptionValue["ProofStyle"] === "Tactics",
        Return[Replace[LeanTacticReplay[env, names, Sequence @@ FilterRules[{opts}, Options[LeanTacticReplay]]], result_Association :> result["Environment"]], Block]
    ];
    If[OptionValue["ProofStyle"] =!= "Terms", Return[Failure["InvalidProofStyle", <|"MessageTemplate" -> "Use \"Terms\", \"Tactics\" or \"Goal\" for \"ProofStyle\"."|>], Block]];
    If[ IntegerQ[handle],
        importConstants[handle, names, OptionValue["Environment"]],
        Failure["NoHandle", <|"MessageTemplate" -> "The environment has no native Lean environment.", "MessageParameters" -> {}|>]
    ]
]

(* The cone in dependency order, each constant as TypeTheory declarations, checked in one batch. When the
   batch fails, the declarations are added one at a time to name the constant TypeTheory rejects. Lean's
   quotient types are TypeTheory's own, under the calculus of inductive constructions that has them since
   TypeTheory 0.13; before, a cone with them is imported, by default, under rules that allow their
   computation as rewrite rules. *)

(* the seconds the last import spent translating Lean's terms and checking them in TypeTheory, for
   typetheory_benchmark.wls, which compares the checking with Lean's kernel *)
$lastImportTimings = <||>

(* the tables an import fills as it reads the constants of the Lean environment handle names; importConstants runs in
   them, and so does typetheory_coverage.wls, so that a table added here reaches the script too *)
SetAttributes[withImportState, HoldRest]

withImportState[handle : _Integer | None, body_] := Block[
    {
        $kinds = <||>, $universes = <||>, $inductives = <||>, $primaries = <||>, $owners = <||>, $used = <||>, $coreTerms = <||>, $fieldTerms = <||>,
        $fieldSeed = None, $handle = handle, $annotationAritiesCache = <||>
    },
    body
]

importConstants[handle_Integer, roots_List, base_] := catchBridgeFailure @ withImportState[
    handle,
    Block[
        {start = SessionTime[], checking, cone, order, baseEnvironment, declarations, environment},
        cone = bridgeCone[roots];
        baseEnvironment = Replace[base, Automatic :> If[AnyTrue[cone, quotientConstantQ] && ! nativeQuotientsQ[], TypeTheoryEnvironment[quotientRules[]], TypeTheoryEnvironment[]]];
        order = Select[cone, Function[name, ! KeyExistsQ[baseEnvironment, constantName[name]]]];
        If[coreTermsQ[] && fieldsTableQ[], $fieldTerms = fieldTable[Catenate[fieldNames /@ order]]];
        declarations = Catenate[Function[name, importedDeclarations[baseEnvironment, name]] /@ order];
        {checking, environment} = AbsoluteTiming[withKernelSeed[$fieldSeed, TypeTheoryEnvironment[baseEnvironment, declarations, Sequence @@ batchOptions[]]]];
        If[FailureQ[environment], locateFailure[baseEnvironment, order, environment]];
        checking += First[AbsoluteTiming[Scan[Function[name, checkRecursor[environment, name]], Select[order, Function[name, constantKind[name] === "inductive"]]]]];
        $lastImportTimings = <|"Translating" -> SessionTime[] - start - checking, "Checking" -> checking|>;
        environment
    ]
]

(* Import a WXF slice written by Native/export/leanexport (slice / slice-batch), with no Lean shim loaded.
   Accepts a WXF file path or an already-deserialized slice Association. *)
importExportSlice[path_String, base_: Automatic] := Block[{tRead, slice},
    If[! FileExistsQ[path], Return[Failure["FileNotFound", <|"MessageTemplate" -> "Slice file `1` does not exist.", "MessageParameters" -> {path}|>]]];
    {tRead, slice} = AbsoluteTiming[Quiet[BinaryDeserialize[ReadByteArray[path]]]];
    If[ ! AssociationQ[slice] || ! AllTrue[{"Order", "Constants", "Inductives", "Table"}, KeyExistsQ[slice, #] &],
        Return[Failure["InvalidSlice", <|"MessageTemplate" -> "`1` is not a valid leanexport WXF slice.", "MessageParameters" -> {path}|>]]
    ];
    Block[{$sliceReadTime = tRead}, importExportSlice[slice, base]]
]

$sliceReadTime = 0.

importExportSlice[slice_Association, base_: Automatic] := catchBridgeFailure @ withImportState[
    None,
    Block[
        {start = SessionTime[], cone, order, baseEnvironment, allFieldNames, declarations, environment, tTable = 0., tDecl = 0., tCheck = 0., tRec = 0.},
        $kinds = First /@ slice["Constants"];
        $universes = Last /@ slice["Constants"];
        $inductives = Replace[Lookup[slice, "Inductives", <||>], Except[_Association] -> <||>] /.
            {parameters_Integer, block_List, nested_Integer, blockConstructors_List, constructors_List} :>
                <|"Parameters" -> parameters, "Block" -> block, "Nested" -> nested, "BlockConstructors" -> blockConstructors, "Constructors" -> constructors|>;
        cone = slice["Order"];
        baseEnvironment = Replace[base, Automatic :> If[AnyTrue[cone, quotientConstantQ] && ! nativeQuotientsQ[], TypeTheoryEnvironment[quotientRules[]], TypeTheoryEnvironment[]]];
        order = Select[cone, Function[name, ! KeyExistsQ[baseEnvironment, constantName[name]]]];
        If[ order === {},
            $lastImportTimings = <|"Reading" -> $sliceReadTime, "Table" -> 0., "Declarations" -> 0., "Checking" -> 0., "Recursors" -> 0., "Translating" -> $sliceReadTime|>;
            Return[baseEnvironment, Block]
        ];
        allFieldNames = Catenate[fieldNames /@ cone];
        If[ Length[allFieldNames] =!= Length[slice["Table"]["Roots"]],
            bridgeFailure["InvalidSlice", "Slice root count (`1`) does not match field count (`2`).", {Length[slice["Table"]["Roots"]], Length[allFieldNames]}]
        ];
        {tTable, $fieldTerms} = AbsoluteTiming[tableFields[allFieldNames, slice["Table"]]];
        {tDecl, declarations} = AbsoluteTiming[Catenate[Function[name, importedDeclarations[baseEnvironment, name]] /@ order]];
        {tCheck, environment} = AbsoluteTiming[withKernelSeed[$fieldSeed, TypeTheoryEnvironment[baseEnvironment, declarations, Sequence @@ batchOptions[]]]];
        If[FailureQ[environment], locateFailure[baseEnvironment, order, environment]];
        tRec = First[AbsoluteTiming[Scan[Function[name, checkRecursor[environment, name]], Select[order, Function[name, constantKind[name] === "inductive"]]]]];
        $lastImportTimings = <|
            "Reading" -> $sliceReadTime, "Table" -> tTable, "Declarations" -> tDecl,
            "Checking" -> tCheck, "Recursors" -> tRec, "Translating" -> $sliceReadTime + (SessionTime[] - start - tCheck - tRec)
        |>;
        environment
    ]
]

(* the names for a slice over a library: the Prelude's Boolean comparisons are Lean's too, and unmapped Lean's would have
   no role, the library's having it, and would compare literals such as 2^32 one successor at a time *)
$libraryLeanNames := Join[$preludeLeanNames, <|HoldComplete["lessEqual"] -> "Nat.ble", HoldComplete["equal"] -> "Nat.beq"|>]

(* A slice over a library environment whose constants the Lean constants of names (HoldComplete[key] -> Lean name, as
   $libraryLeanNames) are read as. An import skips a constant the base has, so here every skipped one must be in names:
   a Lean constant that only shares its name with a constant of the library is refused. Lean's Nat.gcd, Nat.land and the
   other operations the library has no role for get one only with computing True: the kernel then computes them on
   literals, which is faster but unchecked, and the axiom closure of a term that uses them names them. *)
importExportSlice[path_String, base_, names_Association, computing_: False] := importExportSlice[BinaryDeserialize[ReadByteArray[path]], base, names, computing]

importExportSlice[slice_Association, base_, names_Association, computing_: False] := catchBridgeFailure @ Block[{here, repeated, aliases, collisions},
    here = KeySelect[names, Function[key, Replace[key, HoldComplete[name_] :> KeyExistsQ[base, name]]]];
    repeated = Keys[Select[Counts[Values[here]], GreaterThan[1]]];
    If[repeated =!= {}, bridgeFailure["RepeatedName", "The Lean constants `1` are the names of more than one constant.", {repeated}]];
    aliases = Association[KeyValueMap[Function[{key, lean}, lean -> key], here]];
    collisions = Select[Complement[Keys[slice["Constants"]], Keys[aliases]], Function[name, KeyExistsQ[base, name]]];
    If[collisions =!= {}, bridgeFailure["NameCollision", "The Lean constants `1` have the names of other constants of the environment.", {collisions}]];
    Block[{$goalAliases = aliases, $goalNatRoles = If[TrueQ[computing], Keys[Lookup[Replace[Information[base, "NaturalNumbers"], Except[_Association] -> <||>], "Operations", <||>]], Values[$leanNatOperations]]},
        importExportSlice[slice, base]
    ]
]

(* the terms of the fields table, for TypeTheory's compiled kernel to write their rows at once, as it does from 0.17.0
   ($compiledKernelSeed), where the walk of the records finds them; the variable is read held, since coreHead would
   give its value *)
SetAttributes[withKernelSeed, HoldRest]

withKernelSeed[seed_, body_] := Replace[
    ToExpression["WolframInstitute`TypeTheory`PackageScope`$compiledKernelSeed", InputForm, Hold],
    Hold[symbol_Symbol] :> Block[{symbol = seed}, body]
]

(* TypeTheory 0.16 checks a batch with its compiled kernel, after adding the declarations, where it has a library
   for the platform; before, and without one, each declaration is checked as it is added *)
batchOptions[] := batchOptions[] = If[KeyExistsQ[Association[Options[TypeTheoryEnvironment]], Method], {Method -> "Compiled"}, {}]

(* Lean's quotient types are declared at once, as the kernel's own where the rules have them, and
   otherwise as axioms, their computation rewrite rules where the rules allow those *)
importedDeclarations[environment_, "Quot"] /; quotientsQ[environment] := With[{names = $quotientConstants},
    {TypeTheoryQuotients["Eq", names]}
]

importedDeclarations[environment_, "Quot"] := Join[Catenate[leanDeclarations /@ $quotientConstants], quotientComputation[environment, "Quot.lift"], quotientComputation[environment, "Quot.ind"]]

importedDeclarations[environment_, name_String] := leanDeclarations[name]

(* TypeTheory's own failure, introduced by the Lean constant it rejects *)

rejection[name_String, Failure[tag_, data_Association], quotientsQ_] := Failure[
    "RejectedByTypeTheory"
    ,
    Join[
        data
        ,
        <|
            "MessageTemplate" -> enclosedTemplate[
                "TypeTheory rejects the Lean constant " <> name <> ": ",
                Lookup[data, "MessageTemplate", tag],
                If[quotientsQ, " It depends on Lean's quotient types, whose computation needs an environment whose rules have quotients.", ""]
            ]
            ,
            "Constant" -> name
            ,
            "TypeTheoryFailure" -> tag
        |>
    ]
]

(* a failure's message template between two texts: a string, or, as TypeTheory gives since 0.54, a TemplateObject, its
   slots and options kept *)
enclosedTemplate[before_String, template_String, after_String] := before <> template <> after

enclosedTemplate[before_String, TemplateObject[parts_List, rest___], after_String] := TemplateObject[Join[{before}, parts, {after}], rest]

enclosedTemplate[before_String, other_, after_String] := before <> ToString[other] <> after

(* A batch that fails is added again one constant at a time, to name the constant. That replay runs in TypeTheory's
   symbolic kernel, which can fail where the compiled kernel that checked the batch does not, as at its recursion
   limit: only a replay that fails as the batch did locates the batch's failure. *)
locateFailure[baseEnvironment_, order_List, failure_] := Block[{environment = baseEnvironment},
    Scan[
        Function[name,
            environment = TypeTheoryEnvironment[environment, importedDeclarations[environment, name]];
            If[ FailureQ[environment],
                Throw[locatedFailure[name, failure, environment, AnyTrue[order, quotientConstantQ] && ! quotientsQ[baseEnvironment] && ! rewriteRulesAllowedQ[baseEnvironment]], $bridgeTag]
            ]
        ]
        ,
        order
    ];
    Throw[failure, $bridgeTag]
]

(* the replay fails as the batch did: the failure is that of the constant *)
locatedFailure[name_String, Failure[tag_, _], replay : Failure[tag_, _Association], quotientsQ_] := rejection[name, replay, quotientsQ]

(* the replay fails in another way: the batch's failure stays the failure, and the replay's is kept beside it *)
locatedFailure[name_String, Failure[tag_, data_Association], replay_, quotientsQ_] := Failure[
    "RejectedByTypeTheory"
    ,
    Join[
        data
        ,
        <|
            "MessageTemplate" -> enclosedTemplate[
                "TypeTheory rejects the import: ",
                Lookup[data, "MessageTemplate", tag],
                " Added one at a time, the Lean constants first fail at " <> name <> ", in another way (\"ReplayFailure\")."
            ]
            ,
            "TypeTheoryFailure" -> tag
            ,
            "ReplayConstant" -> name
            ,
            "ReplayFailure" -> Replace[replay, failure : Failure[_, _Association] :> rejection[name, failure, quotientsQ]]
        |>
    ]
]

locatedFailure[name_String, _, replay_, quotientsQ_] := rejection[name, replay, quotientsQ]

(* === Quotients === *)

(* Lean's kernel reduces Quot.lift and Quot.ind applied to Quot.mk, a computation rule it has built in, and so
   does TypeTheory's under rules with quotients. Under rules without them that allow rewrite rules, the
   same rule is two rewrite rules, added after the constants they compute with; the names are not Lean
   names, so they cannot clash with a constant. *)

$quotientConstants = {"Quot", "Quot.mk", "Quot.lift", "Quot.ind"}

$quotientRuleNames = {"Quot.lift computes", "Quot.ind computes"}

quotientConstantQ[name_String] := constantKind[name] === "quot"

quotientsQ[environment_] := TrueQ[Information[environment, "Rules"]["Quotients"]]

nativeQuotientsQ[] := TrueQ[TypeTheoryRules["CalculusOfInductiveConstructions"]["Quotients"]]

quotientRules[] := TypeTheoryRules["CalculusOfInductiveConstructions", "RewriteRules" -> True]

rewriteRulesAllowedQ[environment_] := TrueQ[Information[environment, "Rules"]["RewriteRules"]]

quotientComputation[environment_, "Quot.lift"] /; rewriteRulesAllowedQ[environment] := {
    TypeTheoryRewriteRule[
        "Quot.lift computes"
        ,
        ForAll[
            {
                Typed["α", TypeUniverse["u"]],
                Typed["r", TypeSpecifier[{"α", "α"} -> TypeUniverse[0]]],
                Typed["β", TypeUniverse["v"]],
                Typed["f", TypeSpecifier[{"α"} -> "β"]],
                Typed["h", ForAll[{Typed["a", "α"], Typed["b", "α"]}, Implies["r"["a", "b"], Construct[Subscript["Eq", "v"], "β", "f"["a"], "f"["b"]]]]],
                Typed["a", "α"]
            }
            ,
            Construct[Subscript["Quot.lift", "u", "v"], "α", "r", "β", "f", "h", Construct[Subscript["Quot.mk", "u"], "α", "r", "a"]] -> "f"["a"]
        ]
        ,
        "UniverseParameters" -> {"u", "v"}
    ]
}

quotientComputation[environment_, "Quot.ind"] /; rewriteRulesAllowedQ[environment] := {
    TypeTheoryRewriteRule[
        "Quot.ind computes"
        ,
        ForAll[
            {
                Typed["α", TypeUniverse["u"]],
                Typed["r", TypeSpecifier[{"α", "α"} -> TypeUniverse[0]]],
                Typed["β", TypeSpecifier[{Construct[Subscript["Quot", "u"], "α", "r"]} -> TypeUniverse[0]]],
                Typed["mk", ForAll[{Typed["a", "α"]}, "β"[Construct[Subscript["Quot.mk", "u"], "α", "r", "a"]]]],
                Typed["a", "α"]
            }
            ,
            Construct[Subscript["Quot.ind", "u"], "α", "r", "β", "mk", Construct[Subscript["Quot.mk", "u"], "α", "r", "a"]] -> "mk"["a"]
        ]
        ,
        "UniverseParameters" -> {"u"}
    ]
}

quotientComputation[_, _String] := {}

(* === The cone === *)

(* Constructors and recursors come with their inductive type; the others come after what they mention.
   The walk is depth first with a stack of its own, since a cone in Mathlib is deeper than the recursion
   limit: an entry {name, False} visits name, and {primary, True} follows its dependencies. *)

(* The shim walks the cone in Lean, in the order coneOrder gives (EnvStore.lean's bridgeCone), and gives the kinds and
   universe parameters of its constants, those of the blocks' members and recursors included, and each inductive type's
   information as inductiveInformation reads it, from Lean's own record of the type, which then need no more reads; a
   shim before LeanLink 1.2.6 has no such walk, and an unknown constant is coneOrder's to report. *)
bridgeCone[roots_List] := Replace[
    If[bridgeConeQ[], Quiet[decodeWXF[$getBridgeConeFn[$handle, StringRiffle[roots, "\n"]]]], None],
    {
        result : KeyValuePattern[{"Order" -> order_List, "Constants" -> constants_Association}] :> (
            $kinds = Join[$kinds, First /@ constants];
            $universes = Join[$universes, Last /@ constants];
            $inductives = Join[$inductives, Replace[Lookup[result, "Inductives", <||>], Except[_Association] -> <||>] /. {parameters_Integer, block_List, nested_Integer, blockConstructors_List, constructors_List} :>
                <|"Parameters" -> parameters, "Block" -> block, "Nested" -> nested, "BlockConstructors" -> blockConstructors, "Constructors" -> constructors|>];
            order
        ),
        _ :> coneOrder[roots]
    }
]

coneOrder[roots_List] := Block[{visited = <||>, stack = CreateDataStructure["Stack"], order = CreateDataStructure["DynamicArray"]},
    Scan[Function[root, stack["Push", {root, False}]], Reverse[roots]];
    While[! stack["EmptyQ"],
        Replace[
            stack["Pop"]
            ,
            {
                {primary_, True} :> order["Append", primary]
                ,
                {name_, False} :> With[{primary = primaryName[name]},
                    If[ ! KeyExistsQ[visited, primary],
                        visited[primary] = True;
                        stack["Push", {primary, True}];
                        Scan[Function[dependency, stack["Push", {dependency, False}]], Reverse[DeleteCases[constantDependencies[primary], Alternatives @@ ownNames[primary]]]]
                    ]
                ]
            }
        ]
    ];
    Normal[order]
]

(* the types of a block come with its first type, as their constructors and recursors do; a constant is met once
   for each constant that mentions it, so the answer is kept *)
primaryName[name_String] := Lookup[$primaries, name, $primaries[name] = readPrimaryName[name]]

readPrimaryName[name_String] := Switch[ constantKind[name],
    "constructor",
        First[inductiveInformation[constructorInductive[name]]["Block"]]
    ,
    "recursor",
        First[inductiveInformation[recursorInductive[name]]["Block"]]
    ,
    "inductive",
        First[inductiveInformation[name]["Block"]]
    ,
    "quot",
        "Quot"
    ,
    _,
        name
]

(* X.rec, and X.rec_k on the k-th type nested in X's block *)
recursorInductive[name_String] := StringReplace[name, RegularExpression["\\.rec(_\\d+)?$"] -> ""]

(* an inductive type mentions what its constructors mention, and the quotient types what any of the four
   mentions; a string literal is written with the constants that Lean's kernel reads it as *)

constantDependencies[name_String] := DeleteDuplicates @ Join[
    Switch[ constantKind[name],
        "inductive",
            Catenate[usedConstants /@ blockMembers[name]]
        ,
        "quot",
            Catenate[usedConstants /@ $quotientConstants]
        ,
        _,
            usedConstants[name]
    ]
    ,
    If[stringLiteralQ[name], $stringLiteralConstants, {}]
]

$stringLiteralConstants = {"String.ofList", "List.cons", "List.nil", "Char.ofNat", "Char"}

(* Lean reports whether a constant has a string literal with the constants it mentions, so a proof of
   millions of nodes is not read just to look; a shim from before LeanLink 1.1.7 does not, and then the
   expressions are read *)
stringLiteralQ[name_String] := AnyTrue[
    If[constantKind[name] === "inductive", blockMembers[name], {name}],
    Function[member, Replace[Lookup[usedInformation[member], "stringLiterals", None], None :> stringLiteralReadQ[member]]]
]

stringLiteralReadQ[name_String] := ! FreeQ[
    Switch[ constantKind[name],
        "def" | "theorem" | "opaque",
            {leanExpression[name, "Type"], leanExpression[name, "Term"]}
        ,
        _,
            {leanExpression[name, "Type"]}
    ]
    ,
    _LeanLitStr
]

ownNames[name_String] := Switch[ constantKind[name],
    "inductive",
        Join[blockMembers[name], blockRecursors[name]]
    ,
    "quot",
        $quotientConstants
    ,
    _,
        {name}
]

(* the types declared with an inductive type, and all their constructors *)
blockMembers[name_String] := Join[inductiveInformation[name]["Block"], inductiveInformation[name]["BlockConstructors"]]

(* the recursor of each type of the block, then X.rec_k on each container a type is nested in *)
blockRecursors[name_String] := With[{block = inductiveInformation[name]["Block"]},
    Join[Function[type, type <> ".rec"] /@ block, Table[First[block] <> ".rec_" <> ToString[index], {index, inductiveInformation[name]["Nested"]}]]
]

usedConstants[name_String] := With[{used = usedInformation[name]},
    Join[Lookup[used, "type", {}], Lookup[used, "value", {}]]
]

usedInformation[name_String] := Lookup[$used, name, $used[name] = Replace[Quiet[decodeWXF[$getUsedConstantsFn[$handle, name]]], Except[_Association] -> <||>]]

(* the kind LeanImport read for every constant at once, from the environment, or for an internal constant, which it
   leaves out, from those it kept by handle; a constant neither has is read from Lean, as the whole constant, which
   costs its type and value *)
constantKind[name_String] := Lookup[
    $kinds,
    name,
    $kinds[name] = Replace[environmentKind[name], None :> Replace[
        Quiet[decodeWXF[$getConstantFn[$handle, name]]],
        {LeanConstant[_, kind_String, ___] :> kind, _ :> bridgeFailure["UnknownConstant", "Lean has no constant `1`.", {name}]}
    ]]
]

environmentKind[name_String] := Replace[
    Lookup[$environmentTerms, name, None],
    {LeanTerm[data_Association] :> Lookup[data, "Kind", None], _ :> Lookup[Lookup[$internalKinds, $handle, <||>], name, None]}
]

$environmentTerms = <||>

$bridgeDepth = 1000000

(* each subterm Lean shares read once, where the shim can send the table of distinct subterms; an older
   shim writes the term out in full, to a depth no term reaches *)
leanExpression[name_String, field : "Type" | "Term"] := Replace[
    If[ sharedFetchQ[],
        Quiet[sharedExpression[decodeWXF[If[field === "Type", $getTypeSharedFn, $getValueSharedFn][$handle, name]]]],
        Quiet[decodeWXF[If[field === "Type", $getTypeFn, $getValueFn][$handle, name, $bridgeDepth]]]
    ]
    ,
    result_ /; isFFIError[result] || (! sharedFetchQ[] && ! FreeQ[result, _LeanTruncated]) :> bridgeFailure["LeanExpression", "The `2` of `1` could not be read from Lean.", {name, ToLowerCase[field]}]
]

constructorInductive[name_String] := Lookup[$owners, name, $owners[name] = Replace[
    First[leanSpine[Last[forallTelescope[leanExpression[name, "Type"]]]]],
    {LeanConst[inductive_String, _] :> inductive, _ :> bridgeFailure["Constructor", "The type of the constructor `1` does not end in its inductive type.", {name}]}
]]

(* === Inductive types === *)

(* Lean's recursor X.rec takes the parameters, a motive for each type of X's block, a minor premise for
   each constructor of all of them, the indices and the major premise. It ends in X's motive, and the
   motives come right after the parameters: first those of the types declared together, each taking a term
   of its type applied to exactly the parameters, then those of the containers a type of the block is
   nested in. The minor premises name the constructors in order. *)

inductiveInformation[name_String] := Lookup[$inductives, name, $inductives[name] = readInductiveInformation[name]]

readInductiveInformation[name_String] := Block[{typeBinders, recursorBinders, conclusion, motivePosition, numberOfParameters, motiveTypes, block, numberOfMinors, constructors},
    typeBinders = First[forallTelescope[leanExpression[name, "Type"]]];
    {recursorBinders, conclusion} = forallTelescope[leanExpression[name <> ".rec", "Type"]];
    motivePosition = Replace[
        First[leanSpine[conclusion]],
        {LeanBVar[index_Integer] :> Length[recursorBinders] - index, _ :> bridgeFailure["Recursor", "The recursor of `1` does not end in a motive.", {name}]}
    ];
    (* the parameters are as many as the motive of X takes X applied to; fewer would fit too *)
    numberOfParameters = Replace[
        SelectFirst[Range[motivePosition - 1, 0, -1], Function[count, blockTypeOfMotive[Last[recursorBinders[[motivePosition]]], count, motivePosition - count] === {name}], None],
        None :> bridgeFailure["Recursor", "The parameters of `1` could not be read from its recursor.", {name}]
    ];
    motiveTypes = Last /@ TakeWhile[Drop[recursorBinders, numberOfParameters], Function[binder, MatchQ[Last[forallTelescope[Last[binder]]], _LeanSort]]];
    block = Catenate[MapIndexed[Function[{motiveType, position}, blockTypeOfMotive[motiveType, numberOfParameters, First[position]]], motiveTypes]];
    numberOfMinors = Length[recursorBinders] - Length[motiveTypes] - Length[typeBinders] - 1;
    constructors = minorConstructor /@ Take[recursorBinders, {numberOfParameters + Length[motiveTypes] + 1, numberOfParameters + Length[motiveTypes] + numberOfMinors}];
    <|
        "Parameters" -> numberOfParameters,
        "Block" -> block,
        "Nested" -> Length[motiveTypes] - Length[block],
        "BlockConstructors" -> Select[constructors, Function[constructor, MemberQ[block, constructorInductive[constructor]]]],
        "Constructors" -> Select[constructors, Function[constructor, constructorInductive[constructor] === name]]
    |>
]

(* {type} when the motive at that position takes a term of a type of the block: one applied to exactly the
   parameters, bound outside the motive and the motives before it, and then the motive's own indices; {}
   for a container, whose parameters mention the block *)
blockTypeOfMotive[motiveType_, numberOfParameters_Integer, position_Integer] := Block[{binders = First[forallTelescope[motiveType]], numberOfIndices, expected},
    numberOfIndices = Length[binders] - 1;
    expected = Join[
        Table[LeanBVar[numberOfParameters - parameter + position - 1 + numberOfIndices], {parameter, numberOfParameters}],
        Table[LeanBVar[numberOfIndices - index], {index, numberOfIndices}]
    ];
    Replace[leanSpine[Last[Last[binders]]], {{LeanConst[type_String, _], expected} :> {type}, _ :> {}}]
]

minorConstructor[{_, minorType_}] := Replace[
    First[leanSpine[Last[Last[leanSpine[Last[forallTelescope[minorType]]]]]]],
    {LeanConst[constructor_String, _] :> constructor, _ :> bridgeFailure["Recursor", "A minor premise of a recursor does not name its constructor.", {}]}
]

forallTelescope[LeanForall[binderName_, type_, body_, _]] := Block[{rest = forallTelescope[body]},
    {Prepend[First[rest], {binderName, type}], Last[rest]}
]

forallTelescope[expression_] := {{}, expression}

leanSpine[LeanApp[function_, argument_]] := Block[{spine = leanSpine[function]},
    {First[spine], Append[Last[spine], argument]}
]

leanSpine[expression_] := {expression, {}}

(* === Universe parameters === *)

(* Lean reports a constant's universe parameters with the constants it mentions; a shim before LeanLink 1.1.7
   does not, and then they are read off the constant's type, which misses one that does not occur in it *)
universeParameters[name_String] := Lookup[$universes, name, $universes[name] = Replace[Lookup[usedInformation[name], "levelParams", None], None :> readUniverseParameters[name]]]

readUniverseParameters[name_String] := Block[{count, raw, instantiated, pairs, mapping},
    count = SelectFirst[Range[0, 8], Function[n, AssociationQ[typeCheck[LeanConst[name, placeholderLevels[n]], $handle]]], None];
    raw = Cases[fetchField[$handle, name, "Type"], LeanLevelParam[parameter_] :> parameter, Infinity];
    (* a shim before LeanLink 1.1.6 cannot type-check a constant whose type Lean fails to print, such as
       Fin.isLt; a single parameter, or none, is then the one in the type *)
    If[count === None && Length[DeleteDuplicates[raw]] <= 1, Return[DeleteDuplicates[raw], Block]];
    If[ count === None,
        bridgeFailure[
            "UniverseParameters",
            "The universe parameters of `1` could not be read from Lean: `2`",
            {name, typeCheckError[LeanConst[name, placeholderLevels[Length[DeleteDuplicates[raw]]]]]}
        ]
    ];
    If[ count === 0,
        {}
        ,
        instantiated = Cases[typeCheck[LeanConst[name, placeholderLevels[count]], $handle]["Type"], LeanLevelParam[parameter_] :> parameter, Infinity];
        If[Length[raw] =!= Length[instantiated], bridgeFailure["UniverseParameters", "The universe parameters of `1` could not be matched up.", {name}]];
        mapping = Association[Function[pair, Last[pair] -> First[pair]] /@ DeleteDuplicates[Transpose[{raw, instantiated}]]];
        Function[placeholder, Lookup[mapping, placeholder, bridgeFailure["UniverseParameters", "A universe parameter of `1` does not occur in its type.", {name}]]] /@ placeholderNames[count]
    ]
]

(* what Lean's type check says when it does not give a type *)
typeCheckError[expression_] := Replace[Quiet[decodeWXF[$typeCheckFn[$handle, Normal[BinarySerialize[expression]]]]], {message_String :> message, other_ :> ToString[Short[other]]}]

(* placeholders must be Lean names, and distinct, or Lean merges them *)

placeholderNames[n_Integer] := Table["typeTheoryLevel" <> ToString[i], {i, 0, n - 1}]

placeholderLevels[n_Integer] := LeanLevelParam /@ placeholderNames[n]

(* === Declarations === *)

constantName[name_String] /; AssociationQ[$goalAliases] && KeyExistsQ[$goalAliases, name] := First[$goalAliases[name]]

constantName[name_String] := If[constantKind[name] === "recursor", recursorConstantName[name], name]

recursorConstantName[name_String] := Replace[
    StringCases[name, RegularExpression["^(.*)\\.rec_(\\d+)$"] :> {"$1", "$2"}],
    {{{type_, index_}} :> InductiveRecursor[type, ToExpression[index]], _ :> InductiveRecursor[StringDrop[name, -4]]}
]

leanDeclarations[name_String] := Block[{$currentConstant = name, universes = universeParameters[name]},
    Switch[ constantKind[name],
        "inductive",
            inductiveDeclarations[name, universes]
        ,
        "def",
            Prepend[
                natOperationRegistration[name],
                Construct[TypeTheoryDefinition, name, Typed[fieldTerm[name, "Term"], fieldTerm[name, "Type"]], "UniverseParameters" -> universes]
            ]
        ,
        "theorem",
            {Construct[TypeTheoryTheorem, name, fieldTerm[name, "Type"], fieldTerm[name, "Term"], "UniverseParameters" -> universes]}
        ,
        (* an opaque constant's value is checked, as Lean's kernel checks it, and never unfolds *)
        "opaque" /; opaqueDefinitionsQ[],
            {Construct[TypeTheoryDefinition, name, Typed[fieldTerm[name, "Term"], fieldTerm[name, "Type"]], "UniverseParameters" -> universes, "Opaque" -> True]}
        ,
        (* with a TypeTheory before 0.14 an opaque constant is an axiom; the quotient types are axioms only under rules without them *)
        "axiom" | "opaque" | "quot",
            {Construct[TypeTheoryAxiom, name, fieldTerm[name, "Type"], "UniverseParameters" -> universes]}
        ,
        _,
            bridgeFailure["UnsupportedConstant", "`1` is a `2`, which the bridge cannot translate.", {name, constantKind[name]}]
    ]
]

(* the natural numbers of Lean become TypeTheory's natural numbers, so literals mean the same; a type nested in a container is
   declared alone, and TypeTheory finds the nesting as Lean's kernel does *)

inductiveDeclarations[name_String, universes_List] := Block[
    {information = inductiveInformation[name], types, constructors, parameters},
    types = Function[type, type -> fieldTerm[type, "Type"]] /@ information["Block"];
    constructors = Function[constructor, constructor -> fieldTerm[constructor, "Type"]] /@ information["BlockConstructors"];
    parameters = information["Parameters"];
    Join[
        If[ Length[types] == 1,
            {Construct[TypeTheoryInductiveType, name, Last[First[types]], constructors, "Parameters" -> parameters, "UniverseParameters" -> universes]}
            ,
            {Construct[TypeTheoryInductiveType, types, constructors, "Parameters" -> parameters, "UniverseParameters" -> universes]}
        ]
        ,
        If[name === "Nat" && information["BlockConstructors"] === {"Nat.zero", "Nat.succ"}, {TypeTheoryNaturalNumbers["Nat", "Nat.zero", "Nat.succ"]}, {}]
    ]
]

(* Lean's kernel computes these operations on literals with GMP. Registered right after its definition,
   each computes on literals in TypeTheory too, with integers, from TypeTheory 0.10 on. *)

$leanNatOperations = <|
    "Nat.add" -> "Addition",
    "Nat.sub" -> "Subtraction",
    "Nat.mul" -> "Multiplication",
    "Nat.pow" -> "Power",
    "Nat.div" -> "Quotient",
    "Nat.mod" -> "Remainder",
    "Nat.gcd" -> "GCD",
    "Nat.log2" -> "Log2",
    "Nat.land" -> "BitAnd",
    "Nat.lor" -> "BitOr",
    "Nat.xor" -> "BitXor",
    "Nat.shiftLeft" -> "ShiftLeft",
    "Nat.shiftRight" -> "ShiftRight",
    "Nat.beq" -> "Equal",
    "Nat.ble" -> "LessEqual"
|>

(* A TypeTheory goal can already have a natural number type and some
   operations. Never replace its registrations. Lean's other definitions
   are checked as usual, with any new role on the existing type. *)
natOperationRegistration[name_String] /; AssociationQ[$goalAliases] && KeyExistsQ[$goalAliases, "Nat"] := Block[{role},
    role = Lookup[$leanNatOperations, name, None];
    If[role === None || ! natOperationsQ[] || MemberQ[$goalNatRoles, role], Return[{}, Block]];
    {Construct[TypeTheoryNaturalNumbers, constantName["Nat"], constantName["Nat.zero"], constantName["Nat.succ"], Association[role -> name]]}
]

natOperationRegistration[name_String] := If[ KeyExistsQ[$leanNatOperations, name] && natOperationsQ[],
    With[{role = $leanNatOperations[name]},
        {TypeTheoryNaturalNumbers["Nat", "Nat.zero", "Nat.succ", Association[role -> name]]}
    ]
    ,
    {}
]

natOperationsQ[] := natOperationsQ[] = MatchQ[Information[TypeTheoryEnvironment["Prelude"], "NaturalNumbers"], KeyValuePattern["Operations" -> _Association]]

(* TypeTheory 0.14 has opaque definitions, checked as any other and never unfolded *)
opaqueDefinitionsQ[] := opaqueDefinitionsQ[] = KeyExistsQ[Association[Options[TypeTheoryDefinition]], "Opaque"]

(* the recursor TypeTheory generated must have Lean's type, compared at the same placeholder levels *)

checkRecursor[environment_, name_String] := Scan[Function[recursor, checkRecursorType[environment, name, recursor]], blockRecursors[name]]

(* TypeTheory's recursor, at placeholder universe levels, must have Lean's recursor type there: the type TypeTheory's
   kernel infers for it is compared with Lean's, as a core term, by definitional equality, so nothing elaborates the
   type, which for a structure of many fields is large, and no probe declaration is checked and removed. *)

checkRecursorType[environment_, name_String, recursor_String] /; recursorTypeSameQ[environment, recursor] := Null

checkRecursorType[environment_, name_String, recursor_String] := Block[{parameters, levels, storedType, expectedCore, parameter},
    parameters = universeParameters[recursor];
    levels = placeholderLevels[Length[parameters]];
    storedType = Lookup[Lookup[$fieldTerms, recursor, <||>], "Type", None];
    expectedCore = If[ storedType =!= None,
        parameter = coreHead["levelParameter"];
        renameCoreLevels[storedType, Thread[(parameter /@ HoldComplete /@ parameters) -> (parameter /@ HoldComplete /@ placeholderNames[Length[parameters]])]]
        ,
        leanCore @ Replace[
            typeCheck[LeanConst[recursor, levels], $handle],
            {result_Association :> result["Type"], _ :> bridgeFailure["Recursor", "Lean's type check of `1` failed: `2`", {recursor, typeCheckError[LeanConst[recursor, levels]]}]}
        ]
    ];
    If[ ! recursorTypeQ[environment, leanCore[LeanConst[recursor, levels]], expectedCore],
        bridgeFailure["RecursorMismatch", "The recursor TypeTheory generates for `1` does not have the type of Lean's `2`.", {name, recursor}]
    ]
]

(* Most often TypeTheory's recursor has Lean's type as it is, but for the names and kinds of its binders, which
   definitional equality ignores, and the names of its universe parameters: then the types are definitionally equal
   with nothing to infer, and the type Lean's table holds is compared with the record's, the record's universe
   parameters renamed to Lean's in order and every binder None, named and of kind None *)
recursorTypeSameQ[environment_, recursor_String] := Block[
    {
        leanType = Lookup[Lookup[$fieldTerms, recursor, <||>], "Type", None],
        catch = coreHead["catchKernelFailure"],
        constantRecord = coreHead["constantRecord"],
        name = HoldComplete @@ {constantName[recursor]},
        parameter = coreHead["levelParameter"],
        record
    },
    record = catch[constantRecord[environment, name]];
    And[
        leanType =!= None,
        AssociationQ[record],
        Length[record["UniverseParameters"]] == Length[universeParameters[recursor]],
        comparableEqualQ[environment, record["Type"], leanType, Thread[(parameter /@ record["UniverseParameters"]) -> (parameter /@ HoldComplete /@ universeParameters[recursor])]]
    ]
]

(* The generated recursor type and the imported one usually have the same
   structure. Compare those nodes together, ignoring ordinary binder names
   and renaming universe parameters on the record side only. If that does
   not prove equality, use the full canonical comparison below. *)
comparableEqualQ[environment_, recordType_, leanType_, levelRules_List] := Block[{$RecursionLimit = Infinity, $comparableLevelRules = levelRules, $comparableLevelMemo = <||>},
    TrueQ[Block[{$matchedRecursorTerms = <||>},
        matchingTermQ[recordType, leanType]
    ]] || canonicalTypesEqualQ[environment, recordType, leanType, levelRules]
]

(* Each compound record node is visited at most once. Its one matched Lean
   node is an association key so we never traverse both trees with SameQ.
   A second, differently shared match is left to canonicalization. *)
matchingTermQ[record_, lean_] := KeyExistsQ[Lookup[$matchedRecursorTerms, Key[record], If[matchingPartsQ[record, lean], $matchedRecursorTerms[record] = <|lean -> True|>, <||>]], lean]

matchingPartsQ[_, _] := False

(* Lean's recursor takes a parameter at its type without outParam, semiOutParam, optParam or autoParam, which give their
   first argument and which TypeTheory's recursor keeps as the inductive type declares them: they are taken off where the
   environment defines each as that, a function of its arguments that is its first. Both shared DAGs are hash-consed into
   one table of canonical node ids, with universe-parameter renaming folded into level leaves and a separate memo per DAG:
   neither ReplaceAll nor SameQ ever walks an expanded tree. *)
canonicalTypesEqualQ[environment_, recordType_, leanType_, levelRules_List] := Block[
    {
        $RecursionLimit = Infinity, $comparableIntern = <||>, $comparableNext = 0, $annotationArities = annotationArities[environment],
        $comparableLevelRules = levelRules, $comparableLevelMemo = <||>, $comparableMemo = <||>, recordId, leanId
    },
    recordId = comparableTermId[recordType];
    $comparableLevelRules = {};
    $comparableMemo = <||>;
    leanId = comparableTermId[leanType];
    recordId === leanId
]

(* the annotations' arities, worked out once for an import's environment, which every recursor of the import is compared in *)
annotationArities[environment_] := If[ AssociationQ[$annotationAritiesCache],
    Lookup[$annotationAritiesCache, Key[environment], $annotationAritiesCache[environment] = Association[Rule @@@ annotationNames[environment]]],
    Association[Rule @@@ annotationNames[environment]]
]

$annotationAritiesCache = None

comparableIntern[key_] := Lookup[$comparableIntern, Key[key], $comparableIntern[key] = ++$comparableNext]

comparableLevel[level_] := If[ $comparableLevelRules === {},
    level,
    Lookup[$comparableLevelMemo, Key[level], $comparableLevelMemo[level] = (level /. $comparableLevelRules)]
]

comparableTermId[term_] := Lookup[$comparableMemo, Key[term], $comparableMemo[term] = comparableNodeId[term]]

annotationArity[name_String] := Lookup[$annotationArities, name, 0]
annotationArity[_] := 0

annotationNames[environment_] := Select[{{"outParam", 1}, {"semiOutParam", 1}, {"optParam", 2}, {"autoParam", 2}}, Function[pair, firstArgumentQ[environment, pair]]]

firstArgumentQ[environment_, {name_String, arity_Integer}] := With[{catch = coreHead["catchKernelFailure"], constantRecord = coreHead["constantRecord"], held = HoldComplete[name]},
    MatchQ[catch[constantRecord[environment, held]], KeyValuePattern[{"Kind" -> "Definition", "Value" -> value_ /; firstArgumentValueQ[value, arity]}]]
]

firstArgumentValueQ[value_, arity_Integer] := With[{lambda = coreHead["lambdaAbstraction"], variable = coreHead["boundVariable"]},
    MatchQ[value, Nest[lambda[_, _, #, _] &, variable[arity - 1], arity]]
]

(* every binder named and of kind None, a binder with quantities kept as it is; the heads are named outright, as coreHead
   is defined below *)
With[{
    lambda = Symbol["WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction"],
    forall = Symbol["WolframInstitute`TypeTheory`PackageScope`dependentFunctionType"],
    let = Symbol["WolframInstitute`TypeTheory`PackageScope`localDefinition"],
    app = Symbol["WolframInstitute`TypeTheory`PackageScope`application"],
    reference = Symbol["WolframInstitute`TypeTheory`PackageScope`constantReference"],
    projection = Symbol["WolframInstitute`TypeTheory`PackageScope`projection"],
    sort = Symbol["WolframInstitute`TypeTheory`PackageScope`universeSort"],
    variable = Symbol["WolframInstitute`TypeTheory`PackageScope`boundVariable"],
    natural = Symbol["WolframInstitute`TypeTheory`PackageScope`naturalLiteral"]
},
    matchingTermQ[reference[n_, {}], reference[m_, {}]] := n === m;
    matchingTermQ[reference[n_, levels_List], reference[m_, others_List]] := n === m && (comparableLevel /@ levels) === others;
    matchingTermQ[sort[level_], sort[other_]] := comparableLevel[level] === other;
    matchingTermQ[variable[i_Integer], variable[j_Integer]] := i === j;
    matchingTermQ[natural[i_Integer], natural[j_Integer]] := i === j;
    matchingPartsQ[lambda[_, domain_, body_, _String], lambda[_, d_, b_, _String]] := matchingTermQ[domain, d] && matchingTermQ[body, b];
    matchingPartsQ[forall[_, domain_, body_, _String], forall[_, d_, b_, _String]] := matchingTermQ[domain, d] && matchingTermQ[body, b];
    matchingPartsQ[let[_, type_, value_, body_], let[_, t_, v_, b_]] := matchingTermQ[type, t] && matchingTermQ[value, v] && matchingTermQ[body, b];
    matchingPartsQ[app[f_, arg_], app[g_, x_]] := matchingTermQ[f, g] && matchingTermQ[arg, x];
    matchingPartsQ[projection[n_, i_, a_], projection[m_, j_, b_]] := n === m && i === j && matchingTermQ[a, b];

    comparableNodeId[(head : lambda | forall)[_, domain_, body_, binder_String]] := comparableIntern[{head, None, comparableTermId[domain], comparableTermId[body], None}];
    comparableNodeId[(head : lambda | forall)[name_, domain_, body_, binder_]] := comparableIntern[{head, name, comparableTermId[domain], comparableTermId[body], binder}];
    comparableNodeId[let[_, type_, value_, body_]] := comparableIntern[{let, None, comparableTermId[type], comparableTermId[value], comparableTermId[body]}];
    comparableNodeId[app[reference[HoldComplete[name_], _], argument_]] /; annotationArity[name] == 1 := comparableTermId[argument];
    comparableNodeId[app[app[reference[HoldComplete[name_], _], argument_], _]] /; annotationArity[name] == 2 := comparableTermId[argument];
    comparableNodeId[app[function_, argument_]] := comparableIntern[{app, comparableTermId[function], comparableTermId[argument]}];
    comparableNodeId[projection[structure_, index_, structureTerm_]] := comparableIntern[{projection, structure, index, comparableTermId[structureTerm]}];
    comparableNodeId[sort[level_]] := comparableIntern[{sort, comparableLevel[level]}];
    comparableNodeId[reference[name_, levels_List]] := comparableIntern[{reference, name, comparableLevel /@ levels}]
]

comparableNodeId[leaf_] := comparableIntern[comparableLevel[leaf]]

(* DAG-memoized universe-parameter substitution on a core term, so recursor definitional-equality fallback never expands a shared DAG *)
renameCoreLevels[term_, {}] := term

renameCoreLevels[term_, levelRules_List] := Block[
    {$RecursionLimit = Infinity, $comparableLevelRules = levelRules, $comparableLevelMemo = <||>, $renameCoreMemo = <||>},
    renameCoreTerm[term]
]

renameCoreTerm[term_] := Lookup[$renameCoreMemo, Key[term], $renameCoreMemo[term] = renameCoreNode[term]]

With[
    {
        lambda = Symbol["WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction"], forall = Symbol["WolframInstitute`TypeTheory`PackageScope`dependentFunctionType"],
        let = Symbol["WolframInstitute`TypeTheory`PackageScope`localDefinition"], app = Symbol["WolframInstitute`TypeTheory`PackageScope`application"],
        reference = Symbol["WolframInstitute`TypeTheory`PackageScope`constantReference"], projection = Symbol["WolframInstitute`TypeTheory`PackageScope`projection"],
        sort = Symbol["WolframInstitute`TypeTheory`PackageScope`universeSort"]
    },
    renameCoreNode[(head : lambda | forall)[name_, domain_, body_, binder_]] := Construct[head, name, renameCoreTerm[domain], renameCoreTerm[body], binder];
    renameCoreNode[let[name_, type_, value_, body_]] := Construct[let, name, renameCoreTerm[type], renameCoreTerm[value], renameCoreTerm[body]];
    renameCoreNode[app[function_, argument_]] := Construct[app, renameCoreTerm[function], renameCoreTerm[argument]];
    renameCoreNode[projection[structure_, index_, structureTerm_]] := Construct[projection, structure, index, renameCoreTerm[structureTerm]];
    renameCoreNode[sort[level_]] := Construct[sort, comparableLevel[level]];
    renameCoreNode[reference[name_, levels_List]] := Construct[reference, name, comparableLevel /@ levels]
]

renameCoreNode[leaf_] := comparableLevel[leaf]

(* TypeTheory's kernel functions hold their arguments, so they go in as symbols put in place by With *)
recursorTypeQ[environment_, constant_, type_] := With[
    {
        catch = coreHead["catchKernelFailure"],
        checked = coreHead["withCheckedTerms"],
        equalQ = coreHead["definitionallyEqualQ"],
        infer = coreHead["inferType"]
    },
    TrueQ[catch[checked[equalQ[environment, <||>, infer[environment, <||>, constant], type]]]]
]

(* === Terms === *)

(* A Lean expression as a TypeTheory term, built with inert stand-ins for the built-in heads, which would
   evaluate, and turned into the real heads inside HoldComplete. Bound variables get their Lean names,
   cleaned of hygiene and made distinct from the names in scope and from the constants. *)

leanTerm[expression_] := TypeTheoryTerm @@ heldSurface[leanSurface[expression, {}]]

(* === Core terms === *)

(* Lean's terms and TypeTheory's core terms both number bound variables from the innermost binder, so a
   Lean term goes into a declaration as a core term, with no names to choose and each distinct subterm
   translated once: a proof that a tactic writes shares its subterms thousands of times over, and the core
   term shares them as Lean's does. TypeTheory 0.11 takes a core term in a declaration as it is, and its
   kernel checks the declaration; with an earlier TypeTheory, the declaration gets the term's surface
   syntax. TypeTheory's composite heads hold their parts from 0.15 on, so each node is built from its parts
   computed first, with Construct. *)

declarationTerm[expression_] := If[coreTermsQ[], leanCore[expression], leanTerm[expression]]

(* A constant's type or value as a TypeTheory term. Where the shim sends the table of a term's distinct subterms, the
   core term is built from the table by position, each node from its parts' core terms, so that no Lean term is
   rebuilt and no subterm is looked up by its whole structure; the leaves, few and shared across the import, go
   through leanCore's memo. *)
fieldTerm[name_String, field : "Type" | "Term"] := Replace[Lookup[Lookup[$fieldTerms, name, <||>], field, None], None :> readFieldTerm[name, field]]

$fieldTerms = <||>

readFieldTerm[name_String, field : "Type" | "Term"] := If[ coreTermsQ[] && sharedFetchQ[],
    Replace[
        Quiet[decodeWXF[If[field === "Type", $getTypeSharedFn, $getValueSharedFn][$handle, name]]],
        {
            LeanShared[nodes_List] :> sharedCore[nodes],
            _ :> bridgeFailure["LeanExpression", "The `2` of `1` could not be read from Lean.", {name, ToLowerCase[field]}]
        }
    ],
    declarationTerm[leanExpression[name, field]]
]

(* The fields of the constants an import declares, read at once: their types, and the values of those that have one, as
   one table of the distinct subterms of all of them (WXF.fieldsTable in the shim). A node is its kind and four numbers,
   which name names, levels, level lists, literals and other nodes by position: 0 a bound variable, 1 a sort, 2 a
   constant, 3 an application, 4 a lambda, 5 a function type, 6 a let, 7 and 8 a natural number and a string literal, 9 a
   projection, 10 and 11 a free variable and a metavariable. Each node has a depth, 0 for a leaf and one more than its
   deepest part's for another: the core terms of a depth are built together, from those of the depths before, with
   MapThread and Extract, as one list for each depth, which nothing changes after, since a list filled in place costs
   its length each time. The leaves go through leanCore's memo, as Lean expressions, so they are those the other reads
   give. *)

fieldNames[name_String] := Switch[ constantKind[name],
    "inductive",
        Join[blockMembers[name], blockRecursors[name]]
    ,
    "quot",
        $quotientConstants
    ,
    _,
        {name}
]

fieldTable[names_List] := Replace[
    Quiet[decodeWXF[$getFieldsTableFn[$handle, StringRiffle[names, "\n"]]]],
    {table : KeyValuePattern[{"Nodes" -> {__List}, "Depths" -> {__Integer}, "Roots" -> _List}] :> tableFields[names, table], _ -> <||>}
]

tableFields[names_List, table_Association] := Block[
    {
        strings = table["Names"], naturals = table["Naturals"], literals = table["Strings"], owners = names, levelOf = table["Depths"] + 1, roots = table["Roots"],
        levels, levelLists, coreLevelLists, heldNames = <||>, reference = coreHead["constantReference"], kinds, as, bs, cs, ds, order, starts, indexOf, binderNames, levelTerms,
        binders = coreBinder /@ {"default", "implicit", "strictImplicit", "instImplicit"},
        application = coreHead["application"], lambda = coreHead["lambdaAbstraction"], forall = coreHead["dependentFunctionType"],
        let = coreHead["localDefinition"], projection = coreHead["projection"]
    },
    levels = tableLevels[table["Levels"], strings];
    levelLists = table["LevelLists"];
    coreLevelLists = tableCoreLevelLists[levels, levelLists];
    {kinds, as, bs, cs, ds} = Transpose[table["Nodes"]];
    (* the nodes by depth, where each depth starts among them, and each node's place among those of its depth *)
    order = Ordering[levelOf];
    starts = Prepend[Accumulate[BinCounts[levelOf, {1, Max[levelOf] + 1, 1}]], 0];
    indexOf = ConstantArray[0, Length[kinds]];
    indexOf[[order]] = Range[Length[kinds]] - starts[[levelOf[[order]]]];
    binderNames = ConstantArray[None, Length[strings]];
    With[{ids = Union[Pick[as, kinds, 4], Pick[as, kinds, 5], Pick[as, kinds, 6]]},
        binderNames[[ids]] = HoldComplete /@ cleanBinderNames[strings[[ids]]]
    ];
    levelTerms = {tableLeaves[order[[1 ;; starts[[2]]]]]};
    Do[AppendTo[levelTerms, tableLevelTerms[order[[starts[[level]] + 1 ;; starts[[level + 1]]]]]], {level, 2, Length[starts] - 1}];
    $fieldSeed = tableSeed[];
    AssociationThread[names, Function[root, <|"Type" -> tableRootTerm[First[root]], "Term" -> tableRootTerm[Last[root]]|>] /@ roots]
]

(* A universe level can occur in many different argument lists. Translate each referenced ID
   once, then restore list boundaries, including empty lists, in the original order. *)
tableCoreLevelLists[levels_List, lists_List] := Block[{indices = Flatten[lists], used, values = ConstantArray[None, Length[levels]]},
    used = DeleteDuplicates[indices];
    If[used =!= {}, values[[used]] = coreLevel /@ levels[[used]]];
    TakeList[values[[indices]], Length /@ lists]
]

(* the table as TypeTheory's compiled kernel takes it: the terms by depth, each node's row code there, 0 for a leaf, the
   positions of its parts among the terms, an application's function and argument, a binder's type and body, a let's
   type, value and body, a projection's term, and the positions of the fields' types and values, which the records
   hold *)
tableSeed[] := Block[{n = Length[kinds], seedPosition, x, y, z, byKind = PositionIndex[kinds], at},
    seedPosition = ConstantArray[0, n];
    seedPosition[[order]] = Range[n];
    {x, y, z} = ConstantArray[0, {3, n}];
    at = Lookup[byKind, 3, {}];
    x[[at]] = seedPosition[[as[[at]]]];
    y[[at]] = seedPosition[[bs[[at]]]];
    at = Join[Lookup[byKind, 4, {}], Lookup[byKind, 5, {}], Lookup[byKind, 6, {}]];
    x[[at]] = seedPosition[[bs[[at]]]];
    y[[at]] = seedPosition[[cs[[at]]]];
    at = Lookup[byKind, 6, {}];
    z[[at]] = seedPosition[[ds[[at]]]];
    at = Lookup[byKind, 9, {}];
    x[[at]] = seedPosition[[cs[[at]]]];
    <|
        "Terms" -> Join @@ levelTerms,
        "Codes" -> {0, 0, 0, 4, 5, 6, 7, 0, 0, 9, 0, 0}[[kinds[[order]] + 1]],
        "Parts" -> Transpose[{x, y, z}][[order]],
        "Starts" -> starts,
        "Roots" -> seedPosition[[DeleteCases[Union[Flatten[roots]], 0]]]
    |>
]

(* the leaves at positions, each kind's at once: a constant is the core term leanCore gives it, made from its name's and
   level list's, each worked out once, a bound variable or a natural number literal its core term, and a sort or a string
   literal what leanCore gives *)
tableLeaves[positions_List] := Block[{leafValues = ConstantArray[Null, Length[positions]]},
    KeyValueMap[Function[{kind, at}, leafValues[[at]] = tableKindLeaves[kind, positions[[at]]]], PositionIndex[kinds[[positions]]]];
    leafValues
]

tableKindLeaves[2, positions_List] := MapThread[reference, {tableConstantName /@ as[[positions]], coreLevelLists[[bs[[positions]]]]}]
tableKindLeaves[0, positions_List] := coreHead["boundVariable"] /@ as[[positions]]
tableKindLeaves[7, positions_List] := coreHead["naturalLiteral"] /@ naturals[[as[[positions]]]]
tableKindLeaves[_, positions_List] := tableLeaf /@ positions

tableLeaf[position_Integer] := Switch[ kinds[[position]],
    2, reference[tableConstantName[as[[position]]], coreLevelLists[[bs[[position]]]]],
    0, leanCore[LeanBVar[as[[position]]]],
    1, leanCore[LeanSort[levels[[as[[position]]]]]],
    7, leanCore[LeanLitNat[naturals[[as[[position]]]]]],
    8, leanCore[LeanLitStr[literals[[as[[position]]]]]],
    _, bridgeFailure["LeanExpression", "A field of a constant among `1` holds a free variable or a metavariable.", {Short[owners]}]
]

(* the nodes at positions, all of one depth, each kind at once *)
tableConstantName[id_Integer] := Lookup[heldNames, id, heldNames[id] = HoldComplete @@ {constantName[strings[[id]]]}]

(* Gather each kind's node positions once. Applications, for example, need
   only the function and argument columns. Restore the original depth order
   so the terms and the compiled kernel's seed stay aligned. *)
tableLevelTerms[positions_List] := Block[
    {values = ConstantArray[Null, Length[positions]]},
    KeyValueMap[Function[{kind, i}, values[[i]] = tableNodes[kind, positions[[i]]]], PositionIndex[kinds[[positions]]]];
    values
]

tableNodes[3, at_List] := MapThread[application, {tableTerms[as[[at]]], tableTerms[bs[[at]]]}]
tableNodes[4, at_List] := MapThread[lambda, {binderNames[[as[[at]]]], tableTerms[bs[[at]]], tableTerms[cs[[at]]], binders[[ds[[at]] + 1]]}]
tableNodes[5, at_List] := MapThread[forall, {binderNames[[as[[at]]]], tableTerms[bs[[at]]], tableTerms[cs[[at]]], binders[[ds[[at]] + 1]]}]
tableNodes[6, at_List] := MapThread[let, {binderNames[[as[[at]]]], tableTerms[bs[[at]]], tableTerms[cs[[at]]], tableTerms[ds[[at]]]}]
tableNodes[9, at_List] := MapThread[projection, {tableConstantName /@ as[[at]], bs[[at]], tableTerms[cs[[at]]]}]

tableTerms[positions_List] := Extract[levelTerms, Transpose[{levelOf[[positions]], indexOf[[positions]]}]]

tableRootTerm[0] := None
tableRootTerm[position_Integer] := levelTerms[[levelOf[[position]], indexOf[[position]]]]

(* the levels as Lean expressions, each after its parts *)
tableLevels[rows_List, strings_List] := Block[{levels = <||>},
    Do[
        levels[row] = Replace[rows[[row]], {
            {0, _, _} :> LeanLevelZero[],
            {1, inner_, _} :> LeanLevelSucc[levels[inner]],
            {2, first_, second_} :> LeanLevelMax[levels[first], levels[second]],
            {3, first_, second_} :> LeanLevelIMax[levels[first], levels[second]],
            {4, parameter_, _} :> LeanLevelParam[strings[[parameter]]],
            {5, metavariable_, _} :> LeanLevelMVar[strings[[metavariable]]]
        }],
        {row, Length[rows]}
    ];
    Values[levels]
]

(* the nodes go into an Association by position, as sharedExpression's do (Lean.wl) *)
sharedCore[nodes_List] := Block[{$sharedCores = <||>},
    Do[$sharedCores[position] = sharedCoreNode[nodes[[position]]], {position, Length[nodes]}];
    $sharedCores[Length[nodes]]
]

sharedCoreNode[LeanSharedApp[function_Integer, argument_Integer]] := Construct[coreHead["application"], $sharedCores[function], $sharedCores[argument]]

sharedCoreNode[LeanSharedLam[binderName_String, type_Integer, body_Integer, binder_String]] := Construct[
    coreHead["lambdaAbstraction"],
    HoldComplete @@ {cleanBinderName[binderName]},
    $sharedCores[type],
    $sharedCores[body],
    coreBinder[binder]
]

sharedCoreNode[LeanSharedForall[binderName_String, type_Integer, body_Integer, binder_String]] := Construct[
    coreHead["dependentFunctionType"],
    HoldComplete @@ {cleanBinderName[binderName]},
    $sharedCores[type],
    $sharedCores[body],
    coreBinder[binder]
]

sharedCoreNode[LeanSharedLet[binderName_String, type_Integer, value_Integer, body_Integer]] :=
    Construct[coreHead["localDefinition"], HoldComplete @@ {cleanBinderName[binderName]}, $sharedCores[type], $sharedCores[value], $sharedCores[body]]

sharedCoreNode[LeanSharedProj[structure_String, index_Integer, term_Integer]] := Construct[coreHead["projection"], HoldComplete @@ {constantName[structure]}, index, $sharedCores[term]]

sharedCoreNode[leaf_] := leanCore[leaf]

coreTermsQ[] := coreTermsQ[] = With[{type = coreHead["universeSort"][1]},
    ! FailureQ[Quiet[TypeTheoryEnvironment[TypeTheoryEnvironment[], {TypeTheoryAxiom["coreTermsProbe", type]}]]]
]

coreHead[name_String] := coreHead[name] = Symbol["WolframInstitute`TypeTheory`PackageScope`" <> name]

(* each distinct subterm once, for the length of an import *)
leanCore[expression_] := If[ AssociationQ[$coreTerms],
    Lookup[$coreTerms, Key[expression], $coreTerms[expression] = leanCoreNode[expression]]
    ,
    Block[{$coreTerms = <||>},
        leanCore[expression]
    ]
]

$coreTerms = None

leanCoreNode[LeanBVar[index_Integer]] := coreHead["boundVariable"][index]

leanCoreNode[LeanMVar[id_String]] /; AssociationQ[$replayHoles] && KeyExistsQ[$replayHoles, id] := Construct[coreHead["metavariable"], $replayHoles[id]]

leanCoreNode[LeanSort[level_]] := coreHead["universeSort"][coreLevel[level]]

leanCoreNode[LeanConst[name_String, levels_List]] := coreHead["constantReference"][HoldComplete @@ {constantName[name]}, coreLevel /@ levels]

leanCoreNode[LeanApp[function_, argument_]] := Construct[coreHead["application"], leanCore[function], leanCore[argument]]

leanCoreNode[LeanLam[binderName_String, type_, body_, binder_String]] := Construct[
    coreHead["lambdaAbstraction"],
    HoldComplete @@ {cleanBinderName[binderName]},
    leanCore[type],
    leanCore[body],
    coreBinder[binder]
]

leanCoreNode[LeanForall[binderName_String, type_, body_, binder_String]] := Construct[
    coreHead["dependentFunctionType"],
    HoldComplete @@ {cleanBinderName[binderName]},
    leanCore[type],
    leanCore[body],
    coreBinder[binder]
]

leanCoreNode[LeanLet[binderName_String, type_, value_, body_]] := Construct[coreHead["localDefinition"], HoldComplete @@ {cleanBinderName[binderName]}, leanCore[type], leanCore[value], leanCore[body]]

leanCoreNode[LeanLitNat[n_Integer]] := coreHead["naturalLiteral"][n]

leanCoreNode[LeanProj[structure_String, index_Integer, term_]] := Construct[coreHead["projection"], HoldComplete @@ {constantName[structure]}, index, leanCore[term]]

(* a string literal is String.ofList of its characters, as in the surface syntax below *)
leanCoreNode[LeanLitStr[string_String]] := With[{application = coreHead["application"], char = coreConstant["Char"]},
    Construct[
        application
        ,
        coreConstant["String.ofList"]
        ,
        Fold[
            Function[{list, code},
                Construct[
                    application,
                    Construct[application, Construct[application, coreConstant["List.cons", {0}], char], Construct[application, coreConstant["Char.ofNat"], coreHead["naturalLiteral"][code]]],
                    list
                ]
            ]
            ,
            Construct[application, coreConstant["List.nil", {0}], char]
            ,
            Reverse[ToCharacterCode[string]]
        ]
    ]
]

leanCoreNode[other_] := bridgeFailure["UnsupportedExpression", "`1` contains `2`, which the bridge cannot translate.", {$currentConstant, Short[other]}]

coreConstant[name_String, levels_ : {}] := coreHead["constantReference"][HoldComplete @@ {constantName[name]}, levels]

coreBinder[binder_String] := Replace[binder, {"default" -> "Explicit", "implicit" -> "Implicit", "instImplicit" -> "InstanceImplicit", "strictImplicit" -> "StrictImplicit", _ -> "Implicit"}]

coreLevel[LeanLevelZero[]] := 0

coreLevel[LeanLevelSucc[level_]] := coreHead["normalizeLevel"][coreHead["levelSuccessor"][coreLevel[level], 1]]

coreLevel[LeanLevelMax[first_, second_]] := coreHead["normalizeLevel"][coreHead["levelMaximum"][coreLevel[first], coreLevel[second]]]

coreLevel[LeanLevelIMax[first_, second_]] := coreHead["normalizeLevel"][coreHead["levelImpredicativeMaximum"][coreLevel[first], coreLevel[second]]]

coreLevel[LeanLevelParam[name_String]] /; AssociationQ[$goalUniverses] && KeyExistsQ[$goalUniverses, name] := coreHead["levelParameter"][$goalUniverses[name]]

coreLevel[LeanLevelParam[name_String]] := coreHead["levelParameter"][HoldComplete[name]]

heldSurface[surface_] := ReplaceAll[HoldComplete @@ {surface}, $surfaceHeads]

$surfaceHeads = {
    surfaceForAll -> ForAll,
    surfaceFunction -> Function,
    surfaceTyped -> Typed,
    surfaceAnnotation -> Annotation,
    surfaceConstruct -> Construct,
    surfaceSubscript -> Subscript,
    surfaceUniverse -> TypeUniverse,
    surfacePlus -> Plus,
    surfaceMax -> Max,
    surfaceImpredicativeMaximum -> ImpredicativeMaximum,
    surfaceWith -> With,
    surfaceSet -> Set,
    surfacePart -> Part
}

leanSurface[LeanBVar[index_Integer], scope_List] := First[Drop[scope, index]]

leanSurface[LeanSort[level_], _] := surfaceUniverse[levelSurface[level]]

leanSurface[constant : LeanConst[_, _], _] := surfaceConstruct[constantSurface[constant]]

leanSurface[application : LeanApp[_, _], scope_List] := Block[{spine = leanSpine[application]},
    surfaceConstruct @@ Prepend[Function[argument, leanSurface[argument, scope]] /@ Last[spine], headSurface[First[spine], scope]]
]

leanSurface[LeanLam[binderName_String, type_, body_, binder_String], scope_List] := Block[{name = freshBinderName[binderName, scope]},
    surfaceFunction[{binderSurface[name, leanSurface[type, scope], binder]}, leanSurface[body, Prepend[scope, name]]]
]

leanSurface[LeanForall[binderName_String, type_, body_, binder_String], scope_List] := Block[{name = freshBinderName[binderName, scope]},
    surfaceForAll[{binderSurface[name, leanSurface[type, scope], binder]}, leanSurface[body, Prepend[scope, name]]]
]

leanSurface[LeanLet[binderName_String, type_, value_, body_], scope_List] := Block[{name = freshBinderName[binderName, scope]},
    surfaceWith[{surfaceSet[name, surfaceTyped[leanSurface[value, scope], leanSurface[type, scope]]]}, leanSurface[body, Prepend[scope, name]]]
]

leanSurface[LeanLitNat[n_Integer], _] := n

leanSurface[LeanProj[_, index_Integer, structure_], scope_List] := surfacePart[leanSurface[structure, scope], index + 1]

(* Lean's kernel reads a string literal as String.ofList applied to the list of its characters, each
   Char.ofNat of its code point, so it is written that way; the list is built from its end *)
leanSurface[LeanLitStr[string_String], _] := surfaceConstruct[
    "String.ofList"
    ,
    Fold[
        Function[{list, code}, surfaceConstruct[surfaceSubscript["List.cons", 0], "Char", surfaceConstruct["Char.ofNat", code], list]],
        surfaceConstruct[surfaceSubscript["List.nil", 0], "Char"],
        Reverse[ToCharacterCode[string]]
    ]
]

leanSurface[other_, _] := bridgeFailure["UnsupportedExpression", "`1` contains `2`, which the bridge cannot translate.", {$currentConstant, Short[other]}]

headSurface[constant : LeanConst[_, _], _] := constantSurface[constant]

headSurface[other_, scope_List] := leanSurface[other, scope]

constantSurface[LeanConst[name_String, {}]] := constantName[name]

constantSurface[LeanConst[name_String, levels_List]] := surfaceSubscript @@ Prepend[levelSurface /@ levels, constantName[name]]

binderSurface[name_String, type_, "default"] := surfaceTyped[name, type]

binderSurface[name_String, type_, binder_String] := surfaceAnnotation[
    surfaceTyped[name, type],
    Replace[binder, {"implicit" -> "Implicit", "instImplicit" -> "InstanceImplicit", "strictImplicit" -> "StrictImplicit", _ -> "Implicit"}]
]

levelSurface[LeanLevelZero[]] := 0

levelSurface[LeanLevelSucc[level_]] := Replace[levelSurface[level], {n_Integer :> n + 1, other_ :> surfacePlus[other, 1]}]

levelSurface[LeanLevelMax[first_, second_]] := surfaceMax[levelSurface[first], levelSurface[second]]

levelSurface[LeanLevelIMax[first_, second_]] := surfaceImpredicativeMaximum[levelSurface[first], levelSurface[second]]

levelSurface[LeanLevelParam[name_String]] := name

freshBinderName[binderName_String, scope_List] := Block[{base = cleanBinderName[binderName]},
    If[freeBinderNameQ[base, scope], base, First[Select[Table[base <> ToString[i], {i, 1, Length[scope] + 2}], Function[candidate, freeBinderNameQ[candidate, scope]]]]]
]

freeBinderNameQ[name_String, scope_List] := ! MemberQ[scope, name] && ! KeyExistsQ[$kinds, name]

cleanBinderName[binderName_String] := Replace[First[StringSplit[binderName, "._@."], binderName], "" | "_" -> "x"]

cleanBinderNames[binderNames_List] := MapThread[
    Function[{pieces, binderName}, Replace[First[pieces, binderName], "" | "_" -> "x"]],
    {StringSplit[binderNames, "._@."], binderNames}
]

(* ============================================================================ *)
(* To Lean                                                                      *)
(* ============================================================================ *)

(* TypeTheory's prelude constants that Lean has in Init, with the same definitions, except Plus, which
   becomes Nat.add: they compute the same on constructors, so a proof that does not depend on how Plus
   is defined checks in Lean too. The prelude's axioms are Lean's three, with the same types, and its
   quotient types are Lean's; "functionExtensionality" is proved from them, as Lean proves funext. Since
   TypeTheory 0.24 its constructors, theorems and axioms are constants named by strings. *)

$preludeLeanNames = <|
    HoldComplete[True] -> "True"
    ,
    HoldComplete["trueIntroduction"] -> "True.intro"
    ,
    HoldComplete[InductiveRecursor[True]] -> "True.rec"
    ,
    HoldComplete[False] -> "False"
    ,
    HoldComplete[InductiveRecursor[False]] -> "False.rec"
    ,
    HoldComplete[Not] -> "Not"
    ,
    HoldComplete[And] -> "And"
    ,
    HoldComplete["andIntroduction"] -> "And.intro"
    ,
    HoldComplete[InductiveRecursor[And]] -> "And.rec"
    ,
    HoldComplete[Or] -> "Or"
    ,
    HoldComplete["orIntroductionLeft"] -> "Or.inl"
    ,
    HoldComplete["orIntroductionRight"] -> "Or.inr"
    ,
    HoldComplete[InductiveRecursor[Or]] -> "Or.rec"
    ,
    HoldComplete[Equivalent] -> "Iff"
    ,
    HoldComplete["equivalentIntroduction"] -> "Iff.intro"
    ,
    HoldComplete[InductiveRecursor[Equivalent]] -> "Iff.rec"
    ,
    HoldComplete[Equal] -> "Eq"
    ,
    HoldComplete["equalityReflexivity"] -> "Eq.refl"
    ,
    HoldComplete[InductiveRecursor[Equal]] -> "Eq.rec"
    ,
    HoldComplete[Exists] -> "Exists"
    ,
    HoldComplete["existsIntroduction"] -> "Exists.intro"
    ,
    HoldComplete[InductiveRecursor[Exists]] -> "Exists.rec"
    ,
    HoldComplete[NonNegativeIntegers] -> "Nat"
    ,
    HoldComplete["zero"] -> "Nat.zero"
    ,
    HoldComplete["successor"] -> "Nat.succ"
    ,
    HoldComplete[InductiveRecursor[NonNegativeIntegers]] -> "Nat.rec"
    ,
    HoldComplete[Plus] -> "Nat.add"
    ,
    (* Times is Nat.mul, as Plus is Nat.add: both recurse on the second argument, m * 0 is 0 and m * (k + 1) is
       m * k + m by rfl in Lean. Written as TypeTheory's own recursion, a product of large literals was unfolded
       by Lean a unit at a time; Lean's kernel multiplies literals of Nat.mul with integers *)
    HoldComplete[Times] -> "Nat.mul"
    ,
    (* Power, Subtract and the predecessor are Nat.pow, Nat.sub and Nat.pred the same way: m ^ 0 is 1 and
       m ^ (k + 1) is m ^ k * m, m - 0 is m and m - (k + 1) is the predecessor of m - k, by rfl in Lean *)
    HoldComplete[Power] -> "Nat.pow"
    ,
    HoldComplete[Subtract] -> "Nat.sub"
    ,
    HoldComplete[NaturalNumberPredecessor] -> "Nat.pred"
    ,
    HoldComplete[Booleans] -> "Bool"
    ,
    HoldComplete["false"] -> "Bool.false"
    ,
    HoldComplete["true"] -> "Bool.true"
    ,
    HoldComplete[InductiveRecursor[Booleans]] -> "Bool.rec"
    ,
    HoldComplete["not"] -> "Bool.not"
    ,
    HoldComplete["and"] -> "Bool.and"
    ,
    HoldComplete["or"] -> "Bool.or"
    ,
    (* the names the Booleans' constants had before TypeTheory 0.9 *)
    HoldComplete[BooleanFalse] -> "Bool.false"
    ,
    HoldComplete[BooleanTrue] -> "Bool.true"
    ,
    HoldComplete[BooleanNot] -> "Bool.not"
    ,
    HoldComplete[BooleanAnd] -> "Bool.and"
    ,
    HoldComplete[BooleanOr] -> "Bool.or"
    ,
    (* the lists of TypeTheory 0.24, {A}, whose type is named by List itself: as Lean's, a list type is never
       declared, and a binder list such as {Typed[b, Booleans]}, which mentionedConstants also finds, costs
       nothing *)
    HoldComplete[List] -> "List"
    ,
    HoldComplete["{}"] -> "List.nil"
    ,
    HoldComplete["Prepend"] -> "List.cons"
    ,
    HoldComplete[InductiveRecursor[List]] -> "List.rec"
    ,
    (* TypeTheory's pairs and disjoint unions are Lean's Prod and Sum: the same universes, Type u -> Type v ->
       Type (max u v), implicit type arguments, and the constructors, so the recursors' cases, in the same order *)
    HoldComplete[CartesianProductType] -> "Prod"
    ,
    HoldComplete["pair"] -> "Prod.mk"
    ,
    HoldComplete[InductiveRecursor[CartesianProductType]] -> "Prod.rec"
    ,
    HoldComplete[DisjointUnionType] -> "Sum"
    ,
    HoldComplete["left"] -> "Sum.inl"
    ,
    HoldComplete["right"] -> "Sum.inr"
    ,
    HoldComplete[InductiveRecursor[DisjointUnionType]] -> "Sum.rec"
    ,
    HoldComplete[Nonempty] -> "Nonempty"
    ,
    HoldComplete["nonempty"] -> "Nonempty.intro"
    ,
    HoldComplete[InductiveRecursor[Nonempty]] -> "Nonempty.rec"
    ,
    HoldComplete[Subtype] -> "Subtype"
    ,
    HoldComplete["subtype"] -> "Subtype.mk"
    ,
    HoldComplete[InductiveRecursor[Subtype]] -> "Subtype.rec"
    ,
    HoldComplete[QuotientType] -> "Quot"
    ,
    HoldComplete[QuotientIntroduction] -> "Quot.mk"
    ,
    HoldComplete[QuotientLift] -> "Quot.lift"
    ,
    HoldComplete[QuotientInduction] -> "Quot.ind"
    ,
    HoldComplete["quotientSoundness"] -> "Quot.sound"
    ,
    HoldComplete["propositionalExtensionality"] -> "propext"
    ,
    HoldComplete["functionExtensionality"] -> "funext"
    ,
    HoldComplete["choice"] -> "Classical.choice"
    ,
    (* the names these constants had before TypeTheory 0.24, as symbols *)
    HoldComplete[TrueIntroduction] -> "True.intro"
    ,
    HoldComplete[AndIntroduction] -> "And.intro"
    ,
    HoldComplete[OrIntroductionLeft] -> "Or.inl"
    ,
    HoldComplete[OrIntroductionRight] -> "Or.inr"
    ,
    HoldComplete[EquivalentIntroduction] -> "Iff.intro"
    ,
    HoldComplete[EqualityReflexivity] -> "Eq.refl"
    ,
    HoldComplete[ExistsIntroduction] -> "Exists.intro"
    ,
    HoldComplete[NaturalNumberZero] -> "Nat.zero"
    ,
    HoldComplete[NaturalNumberSuccessor] -> "Nat.succ"
    ,
    HoldComplete[NonemptyIntroduction] -> "Nonempty.intro"
    ,
    HoldComplete[SubtypeIntroduction] -> "Subtype.mk"
    ,
    HoldComplete[QuotientSoundness] -> "Quot.sound"
    ,
    HoldComplete[PropositionalExtensionality] -> "propext"
    ,
    HoldComplete[FunctionExtensionality] -> "funext"
    ,
    HoldComplete[Choice] -> "Classical.choice"
|>

$leanKeywords = {
    "fun",
    "let",
    "have",
    "show",
    "from",
    "at",
    "by",
    "do",
    "then",
    "else",
    "if",
    "match",
    "with",
    "Type",
    "Prop",
    "Sort",
    "theorem",
    "def",
    "axiom",
    "inductive",
    "where",
    "in",
    "end",
    "namespace",
    "open",
    "forall",
    "exists",
    "structure",
    "class",
    "instance",
    "variable",
    "universe",
    "section",
    "mutual",
    "deriving",
    "calc",
    "suffices",
    "this"
}

TypeTheoryToLean[environment_TypeTheoryEnvironment, name : Except[_List], opts : OptionsPattern[]] := TypeTheoryToLean[environment, {name}, opts]

TypeTheoryToLean[environment_TypeTheoryEnvironment, names_List, opts : OptionsPattern[]] := catchBridgeFailure @ Block[{
    declarations,
    prelude,
    $environment = environment,
    $typeTheoryLibraryNames,
    $rawTacticImport = False,
    $declarationIndex,
    $constructorOwners,
    $blockOwners,
    $leanClasses,
    $exportProofStyle = OptionValue["ProofStyle"],
    $assignmentSyntax = False,
    $canNestCommand = False,
    $nestCommand = False,
    $exportProofStates = <||>,
    $exportPrefix = None,
    $exportDeclarations,
    $exportTacticContext = OptionValue["LeanEnvironment"],
    $preludeLeanNames = $preludeLeanNames,
    leanEnvironment = OptionValue["LeanEnvironment"],
    needed,
    theorems,
    verdict,
    source
},
    If[! MemberQ[{"Terms", "Tactics"}, $exportProofStyle], bridgeFailure["InvalidProofStyle", "Use \"Terms\" or \"Tactics\" for \"ProofStyle\", not `1`.", {$exportProofStyle}]];
    If[! MatchQ[leanEnvironment, None | _LeanEnvironment], bridgeFailure["InvalidLeanEnvironment", "Give a LeanEnvironment or None for \"LeanEnvironment\".", {}]];
    If[$exportProofStyle === "Tactics" && AnyTrue[names, replayedTheoremQ[environment, #]&], Return[exportReplayedTheorems[environment, names, leanEnvironment], Block]];
    prelude = TypeTheoryEnvironment["Prelude"];
    $typeTheoryLibraryNames = typeTheoryLibraryNames[environment, prelude, names];
    If[Length[names] === 1 && $exportProofStyle === "Tactics", $exportPrefix = liveStepPrefix[environment, First[names]]];
    declarations = Which[
        TrueQ[$renderGoal] && $rawTacticImport && names === {LeanLinkGoalProbe},
            {WolframInstitute`TypeTheory`PackageScope`declarationOf[environment, HoldComplete[LeanLinkGoalProbe], "Exact"]}
        ,
        AssociationQ[$exportPrefix],
            Append[stepBaseDeclarations[$exportPrefix["Base"]], WolframInstitute`TypeTheory`PackageScope`declarationOf[environment, $exportPrefix["Key"], "Exact"]]
        ,
        True,
            Normal[environment]
    ];
    $exportDeclarations = declarations;
    (* In a tactic proof Lean infers the implicit arguments of congrArg. Keep the
       explicit proof and its own argument order in the term exporter. *)
    If[ $exportProofStyle === "Tactics",
        AssociateTo[$preludeLeanNames, $tacticPreludeNames];
        (* A user theorem named by a string can look like an imported Lean
           constant. An attached script identifies a local proof to emit. *)
        Scan[Function[name, AssociateTo[$typeTheoryLibraryNames, name -> True]], Cases[declarations, TypeTheoryTheorem[name_String, _, _, ___, "Tactics" -> {__TypeTheoryTactic}, ___] :> name]]
    ];
    checkLeanRules[environment];
    If[FailureQ[declarations], Throw[declarations, $bridgeTag]];
    $declarationIndex = Association[Function[declaration, declarationKey[declaration] -> declaration] /@ declarations];
    $constructorOwners = Association[Catenate[constructorOwners /@ declarations]];
    $blockOwners = Association[Catenate[blockOwners /@ declarations]];
    $leanClasses = classKeys[declarations];
    Scan[Function[name, If[! KeyExistsQ[environment, name], bridgeFailure["UnknownConstant", "`1` is not declared in the environment.", {name}]]], names];
    needed = exportOrder[Function[name, ownerKey[HoldComplete[name]]] /@ names];
    If[$exportProofStyle === "Tactics", Scan[Function[name, requireTacticProof[HoldComplete[name], needed]], names]];
    (* a prelude constant is written as Lean's only if it is the prelude's own *)
    Scan[
        Function[key, If[environment @@ key =!= prelude @@ key, bridgeFailure["PreludeChanged", "`1` is not the prelude's, so it cannot be written as Lean's.", {HoldForm @@ key}]]]
        ,
        Select[
            DeleteDuplicates[Catenate[Function[key, mentionedConstants[$declarationIndex[key]]] /@ needed]],
            Function[key, KeyExistsQ[$preludeLeanNames, ownerKey[key]] && FreeQ[key, InductiveRecursor]]
        ]
    ];
    If[TrueQ[$renderGoal], $goalAliases = goalExportNames[needed, prelude]];
    source = declarationSource[needed];
    If[ $exportProofStyle === "Tactics" && needed =!= {},
        theorems = Select[needed, MatchQ[$declarationIndex[#], _TypeTheoryTheorem]&];
        verdict = catchBridgeFailure[verifyTacticExport[source, leanEnvironment, theorems, needed]];
        If[ $canNestCommand && MatchQ[verdict, Failure["LeanTacticSyntax", _]],
            $nestCommand = True;
            source = declarationSource[needed];
            verdict = catchBridgeFailure[verifyTacticExport[source, leanEnvironment, theorems, needed]]
        ];
        If[ MatchQ[verdict, Failure["LeanTacticSyntax", _]],
            (* Lean can infer different implicit arguments for surface tactics.
               Keep the individual assignments and write their arguments
               explicitly. A failed axiom or kernel audit is always final. *)
            $assignmentSyntax = True;
            source = declarationSource[needed];
            verifyTacticExport[source, leanEnvironment, theorems, needed]
            ,
            If[FailureQ[verdict], Throw[verdict, $bridgeTag]]
        ]
    ];
    source
]

declarationSource[needed_] := StringRiffle[
    Join[{"-- Generated by LeanLink's TypeTheoryToLean: TypeTheory declarations, for Lean's kernel to check."}, Function[key, declarationText[$declarationIndex[key]]] /@ needed],
    "\n\n"
] <> "\n"

(* Lean's kernel follows the calculus of inductive constructions, TypeTheory's rules with Prop. Without Prop
   a recursor eliminates a universe above Lean's and a theorem may state a type, and Lean has no rewrite
   rules, so the computation an environment's rewrite rules give would be lost; only the quotient rules the
   import adds are Lean's own. *)

checkLeanRules[environment_TypeTheoryEnvironment] := Block[{rules = Information[environment, "Rules"], rewriteRules = DeleteCases[Information[environment, "RewriteRules"], Alternatives @@ $quotientRuleNames]},
    If[ rules["Prop"] === False,
        bridgeFailure["UnsupportedRules", "The environment follows the rules `1`, which have no Prop, and Lean's kernel follows the calculus of inductive constructions.", {rules["Name"]}]
    ];
    If[MatchQ[rewriteRules, {__}], bridgeFailure["UnsupportedRules", "The environment has the rewrite rules `1`, which Lean's kernel does not have.", {rewriteRules}]]
]

(* the name a declaration introduces, held, the first type's for a block of mutually inductive types; an
   inductive type's constructors and recursors belong to it, and the other types of its block to the first *)

declarationKey[declaration_] := Replace[
    declaration
    ,
    {
        TypeTheoryInductiveType[{(Rule | RuleDelayed)[first_, _], ___}, _List, ___] :> HoldComplete[first],
        (TypeTheoryAxiom | TypeTheoryDefinition | TypeTheoryTheorem | TypeTheoryInductiveType)[name_, ___] :> HoldComplete[name]
    }
]

declarationKey[declaration_TypeTheoryNaturalNumbers] := None

declarationKey[declaration_TypeTheoryQuotients] := None

constructorOwners[TypeTheoryInductiveType[types : {(_Rule | _RuleDelayed)..}, {constructors___}, ___]] := With[{names = Cases[HoldComplete @@ {types}, (Rule | RuleDelayed)[name_, _] :> HoldComplete[name], {2}]},
    Join[
        Cases[HoldComplete[constructors], (Rule | RuleDelayed)[constructor_, constructorType_] :> (HoldComplete[constructor] -> resultHead[HoldComplete[constructorType]])],
        Function[name, Replace[name, HoldComplete[type_] :> (HoldComplete[InductiveRecursor[type]] -> name)]] /@ names
    ]
]

constructorOwners[TypeTheoryInductiveType[name_, _, {constructors___}, ___]] := Join[
    Cases[HoldComplete[constructors], (Rule | RuleDelayed)[constructor_, _] :> (HoldComplete[constructor] -> HoldComplete[name])],
    {HoldComplete[InductiveRecursor[name]] -> HoldComplete[name]}
]

constructorOwners[_] := {}

blockOwners[TypeTheoryInductiveType[types : {(_Rule | _RuleDelayed)..}, _List, ___]] := With[{names = Cases[HoldComplete @@ {types}, (Rule | RuleDelayed)[name_, _] :> HoldComplete[name], {2}]},
    Function[name, name -> First[names]] /@ Rest[names]
]

blockOwners[_] := {}

(* the type a constructor's type ends in *)
resultHead[HoldComplete[(ForAll | Function)[_, body_]]] := resultHead[HoldComplete[body]]

resultHead[HoldComplete[Implies[_, codomain_]]] := resultHead[HoldComplete[codomain]]

resultHead[HoldComplete[TypeSpecifier[_ -> codomain_]]] := resultHead[HoldComplete[codomain]]

resultHead[HoldComplete[_ -> codomain_]] := resultHead[HoldComplete[codomain]]

resultHead[HoldComplete[Construct[head_, ___]]] := resultHead[HoldComplete[head]]

resultHead[HoldComplete[Subscript[head_, ___]]] := HoldComplete[head]

resultHead[HoldComplete[Subscript[head_, ___][___]]] := HoldComplete[head]

resultHead[HoldComplete[head_[___]]] := HoldComplete[head]

resultHead[HoldComplete[head_]] := HoldComplete[head]

(* the recursor on a type nested in X's block, InductiveRecursor[X, k], belongs where X's does *)
ownerKey[key_HoldComplete] := With[{owner = Lookup[$constructorOwners, Replace[key, HoldComplete[InductiveRecursor[type_, _Integer]] :> HoldComplete[InductiveRecursor[type]]], key]},
    Lookup[$blockOwners, owner, owner]
]

(* a constant is Lean's own when it came from Lean, as a string name none of TypeTheory's library environments
   declares, or is a prelude constant Lean has. The libraries name their constants by strings too: the prelude's
   "equal", the WolframLanguage environment's "sequenceOf", and so the recursor InductiveRecursor["sequenceOf"] *)

leanSideQ[key_HoldComplete] := Or[
    KeyExistsQ[$preludeLeanNames, key],
    MatchQ[key, HoldComplete[_String] | HoldComplete[InductiveRecursor[_String] | InductiveRecursor[_String, _Integer]]] && ! libraryStringNameQ[key]
]

libraryStringNameQ[key_HoldComplete] := MatchQ[
    key,
    HoldComplete[name_String | InductiveRecursor[name_String] | InductiveRecursor[name_String, _Integer]] /; KeyExistsQ[$typeTheoryLibraryNames, name]
]

$typeTheoryLibraryNames = <||>

(* the string names TypeTheory's library environments declare, the Prelude's, the Integers', the WolframLanguage
   environment's and the others', which TypeTheory lists in the failure for a name it has no environment for; made
   once in a session *)

(* A goal over the prelude and user symbols needs no other library.
   The same holds for Lean constants imported over the empty store.
   Their names are strings, including inside recursor keys. Only the
   tactic and goal printers may add a local target to that set. Preserve
   the library lookup for mixed stores and the default term syntax. *)
typeTheoryLibraryNames[env_, prelude_, requested_] := Block[{keys = Keys[env], strings, known = Select[Keys[prelude], StringQ], tactic = TrueQ[$renderGoal] || $exportProofStyle === "Tactics"},
    strings = Select[keys, StringQ];
    If[SubsetQ[known, strings], Return[AssociationMap[True&, strings], Block]];
    With[{library = If[StringQ[First[env]["LibraryName"]], First[env], First[env]["Library"]]},
        Which[
            MatchQ[library, _Symbol] && StringQ[library["LibraryName"]],
                AssociationMap[True&, Select[Keys[TypeTheoryEnvironment[library]], StringQ]]
            ,
            library === None && AllTrue[keys, MatchQ[#, _String | InductiveRecursor[_String] | InductiveRecursor[_String, _Integer]] || (tactic && MemberQ[requested, #])&],
                $rawTacticImport = tactic;
                <||>
            ,
            True,
                typeTheoryLibraryNames[]
        ]
    ]
]

typeTheoryLibraryNames[] := typeTheoryLibraryNames[] = Association @ Thread[
    Select[DeleteDuplicates[Catenate[Keys /@ Select[TypeTheoryEnvironment /@ libraryEnvironmentNames[], ! FailureQ[#]&]]], StringQ] -> True
]

libraryEnvironmentNames[] := Replace[
    Quiet[TypeTheoryEnvironment["LeanLink: no such environment"]],
    {failure_Failure :> Replace[Last[failure["MessageParameters"], {}], Except[{__String}] -> {"Prelude"}], _ -> {"Prelude"}}
]

(* the types used as classes, by an instance or an instance-implicit binder, which Lean declares with class
   inductive; Lean refuses the binder [x : T] for a T that is not a class *)

classKeys[declarations_List] := DeleteDuplicates[Join[
    Cases[declarations, TypeTheoryDefinition[_, Typed[_, type_], ___, (Rule | RuleDelayed)["Instance", True], ___] :> resultHead[HoldComplete[type]]],
    Cases[declarations, Annotation[Typed[_, type_], "InstanceImplicit"] :> resultHead[HoldComplete[type]], Infinity]
]]

$leanClasses = {}

(* a class of TypeTheory's own, or Lean's Nonempty *)

leanClassQ[key_HoldComplete] := MemberQ[$leanClasses, key] && (! KeyExistsQ[$preludeLeanNames, key] || key === HoldComplete[Nonempty])

exportOrder[roots_List] := Block[{$visited = <||>},
    Flatten[Last[Reap[Scan[visitDeclaration, roots], $exportTag]]]
]

visitDeclaration[key_HoldComplete] := Block[{owner = ownerKey[key]},
    If[ ! leanSideQ[owner] && ! KeyExistsQ[$visited, owner] && KeyExistsQ[$declarationIndex, owner],
        $visited[owner] = True;
        Scan[visitDeclaration, DeleteCases[mentionedConstants[$declarationIndex[owner]], owner]];
        Sow[owner, $exportTag]
    ]
]

(* Annotations and held tactics can contain arbitrary metadata. In
   particular a Refine telescope is a list of Associations, even when
   the proof has no mathematical dependency on the Association type. *)
(* A local value can be the sole reference to an exported declaration.
   Include it even when the ordinary display form has erased the let. *)
mentionedConstants[TypeTheoryAxiom[LeanLinkGoalProbe, _, ___]] /; TrueQ[$interactiveHeader] && $stepTelescope =!= None := DeleteDuplicates[Cases[$stepTelescope, WolframInstitute`TypeTheory`PackageScope`constantReference[name_HoldComplete, _] :> ownerKey[name], {0, Infinity}]]

mentionedConstants[declaration_] := DeleteDuplicates[Cases[
    Replace[declaration, TypeTheoryTheorem[name_, statement_, proof_, ___] :> HoldComplete[name, statement, proof]],
    name : (_Symbol | _String | InductiveRecursor[_] | InductiveRecursor[_, _Integer]) /; KeyExistsQ[$environment, name] :> ownerKey[HoldComplete[name]],
    {0, Infinity},
    Heads -> True
]]

(* === Lean names === *)

leanName[key_HoldComplete] := Which[
    KeyExistsQ[$preludeLeanNames, key],
        $preludeLeanNames[key]
    ,
    MatchQ[key, HoldComplete[_String]] && ! libraryStringNameQ[key],
        First[key]
    ,
    MatchQ[key, HoldComplete[InductiveRecursor[_]]],
        leanName[Replace[key, HoldComplete[InductiveRecursor[inductive_]] :> HoldComplete[inductive]]] <> ".rec"
    ,
    MatchQ[key, HoldComplete[InductiveRecursor[_, _Integer]]],
        Replace[key, HoldComplete[InductiveRecursor[inductive_, index_]] :> leanName[HoldComplete[inductive]] <> ".rec_" <> ToString[index]]
    ,
    KeyExistsQ[$constructorOwners, key],
        leanName[$constructorOwners[key]] <> "." <> identifierBase[key]
    ,
    True,
        "TypeTheory." <> identifierBase[key]
]

$formalLetters = Association[Join[
    Table[ToExpression["HoldComplete[\\[Formal" <> letter <> "]]"] -> ToLowerCase[letter], {letter, CharacterRange["A", "Z"]}]
    ,
    Table[ToExpression["HoldComplete[\\[FormalCapital" <> letter <> "]]"] -> letter, {letter, CharacterRange["A", "Z"]}]
    ,
    Table[
        ToExpression["HoldComplete[\\[Formal" <> greek <> "]]"] -> ToLowerCase[ToExpression["\"\\[" <> greek <> "]\""]],
        {greek, {"Alpha", "Beta", "Gamma", "Delta", "Epsilon", "Lambda", "Mu", "Sigma", "Tau", "Phi", "Psi", "Omega"}}
    ]
]]

identifierBase[key_HoldComplete] := Block[
    {text = Replace[key, {held_ /; KeyExistsQ[$formalLetters, held] :> $formalLetters[held], HoldComplete[symbol_Symbol] :> SymbolName[Unevaluated[symbol]], HoldComplete[name_String] :> name, _ :> "x"}]},
    Replace[StringReplace[text, Except[WordCharacter | "_" | "'" | "."] -> "_"], {"" -> "x", word_ /; DigitQ[StringTake[word, 1]] :> "x" <> word}]
]

(* a binder's identifier: its own name, unless the scope or Lean's keywords already have it *)

freshIdentifier[key_HoldComplete, scope_Association] := Block[{base = StringReplace[identifierBase[key], "." -> "_"]},
    First[Select[Prepend[Table[base <> ToString[i], {i, 1, Length[scope] + 2}], base], Function[candidate, ! MemberQ[Values[scope], candidate] && ! MemberQ[$leanKeywords, candidate]]]]
]

(* === Declarations as Lean source === *)

declarationText[TypeTheoryAxiom[name_, type_, options___]] := Block[{$universeNames = universeNames[HoldComplete[options]]},
    "axiom "
    <> leanName[HoldComplete[name]]
    <> universeSuffix[]
    <> " : " <> If[TrueQ[$renderGoal] && HoldComplete[name] === HoldComplete[LeanLinkGoalProbe] && $stepTelescope =!= None, stepTelescopeText[$environment, $stepTelescope], leanText[type, <||>]]
]

(* an instance of a class is Lean's instance too, and an opaque definition Lean's opaque *)

declarationText[TypeTheoryDefinition[name_, Typed[value_, type_], options___]] := Block[{$universeNames = universeNames[HoldComplete[options]], attribute, keyword},
    attribute = If[MemberQ[HoldComplete[options], (Rule | RuleDelayed)["Instance", True]] && leanClassQ[resultHead[HoldComplete[type]]], "@[instance] ", ""];
    keyword = If[MemberQ[HoldComplete[options], (Rule | RuleDelayed)["Opaque", True]], "noncomputable opaque ", "noncomputable def "];
    attribute <> keyword <> leanName[HoldComplete[name]] <> universeSuffix[] <> " : " <> leanText[type, <||>] <> " :=\n  " <> leanText[value, <||>]
]

declarationText[TypeTheoryTheorem[name_, statement_, proof_, options___]] := Block[{$universeNames = universeNames[HoldComplete[options]], tactics},
    tactics = If[$exportProofStyle === "Tactics", recordedLeanTactics[HoldComplete[options]], {}];
    "theorem " <> leanName[HoldComplete[name]] <> universeSuffix[] <> " : " <> If[ tactics === {},
        leanText[statement, <||>]
        ,
        With[{type = WolframInstitute`TypeTheory`PackageScope`constantRecord[$environment, HoldComplete[name]]["Type"]},
            If[FreeQ[type, _WolframInstitute`TypeTheory`PackageScope`localDefinition], leanText[statement, <||>], stepTelescopeText[$environment, type]]
        ]
    ] <> If[tactics === {}, " :=\n  " <> leanText[proof, <||>], " := by\n" <> tacticScriptText[HoldComplete[name], tactics]]
]

(* in its constructors' types the inductive type is a local of Lean's, named without universe levels, as
   every type of a mutual block is in all of its constructors *)

declarationText[TypeTheoryInductiveType[types : {(_Rule | _RuleDelayed)..}, {constructors___}, options___]] := Block[{
    $universeNames = universeNames[HoldComplete[options]],
    $declaredInductive = Cases[HoldComplete @@ {types}, (Rule | RuleDelayed)[name_, _] :> HoldComplete[name], {2}],
    owned = Cases[HoldComplete[constructors], (Rule | RuleDelayed)[constructor_, constructorType_] :> {HoldComplete[constructor], HoldComplete[constructorType]}]
},
    "mutual\n" <> StringRiffle[
        Cases[
            HoldComplete @@ {types},
            (Rule | RuleDelayed)[name_, type_] :> inductiveText[HoldComplete[name], HoldComplete[type], Select[owned, Function[constructor, resultHead[Last[constructor]] === HoldComplete[name]]]],
            {2}
        ]
        ,
        "\n"
    ] <> "\nend"
]

declarationText[TypeTheoryInductiveType[name_, type_, {constructors___}, options___]] := Block[{$universeNames = universeNames[HoldComplete[options]], $declaredInductive = {HoldComplete[name]}},
    inductiveText[
        HoldComplete[name],
        HoldComplete[type],
        Cases[HoldComplete[constructors], (Rule | RuleDelayed)[constructor_, constructorType_] :> {HoldComplete[constructor], HoldComplete[constructorType]}]
    ]
]

inductiveText[name_HoldComplete, type_HoldComplete, constructors_List] := Block[{keyword, header},
    keyword = If[leanClassQ[name] && Length[$declaredInductive] === 1, "class inductive ", "inductive "];
    header = keyword <> leanName[name] <> universeSuffix[] <> " : " <> heldLeanText[type, <||>] <> " where";
    header <> StringJoin[Function[constructor, "\n  | " <> identifierBase[First[constructor]] <> " : " <> heldLeanText[Last[constructor], <||>]] /@ constructors]
]

declarationText[other_] := bridgeFailure["UnsupportedDeclaration", "`1` cannot be written as Lean source.", {Short[other]}]

universeNames[HoldComplete[options___]] := Association[
    Function[parameter,
        parameter -> identifierBase[parameter]
    ] /@ Catenate[Cases[HoldComplete[options], (Rule | RuleDelayed)["UniverseParameters", {parameters___}] :> (HoldComplete /@ Unevaluated[{parameters}])]]
]

universeSuffix[] := If[Length[$universeNames] === 0, "", ".{" <> StringRiffle[Values[$universeNames], ", "] <> "}"]

(* === Terms as Lean source === *)

(* Every application is written with @, so Lean fills in no argument, whatever its binders are. *)

SetAttributes[leanText, HoldFirst]

leanText[ForAll[{binders___}, body_], scope_Association] := binderChain[HoldComplete /@ Unevaluated[{binders}], HoldComplete[body], scope, " -> ", "", "->"]

(* @fun, so that Lean does not put implicit lambdas in front of it: a recursor Lean makes for an inductive
   type written here takes the binders of its constructors, implicit ones included, where TypeTheory's takes
   them explicit, and the two differ only in what Lean's elaborator, not its kernel, reads *)

leanText[Function[{binders___}, body_], scope_Association] := binderChain[HoldComplete /@ Unevaluated[{binders}], HoldComplete[body], scope, " ", "@fun ", "=>"]

leanText[Implies[domain_, codomain_], scope_Association] := "(" <> leanText[domain, scope] <> " -> " <> leanText[codomain, scope] <> ")"

leanText[TypeSpecifier[{domains___} -> codomain_], scope_Association] := Block[{domainTexts = Function[domain, heldLeanText[domain, scope] <> " -> "] /@ (HoldComplete /@ Unevaluated[{domains}])},
    "(" <> StringJoin[domainTexts] <> leanText[codomain, scope] <> ")"
]

(* A -> B, as TypeTheory reads a function type back since 0.18 *)
leanText[domain_ -> codomain_, scope_Association] := "(" <> leanText[domain, scope] <> " -> " <> leanText[codomain, scope] <> ")"

leanText[Typed[term_, type_], scope_Association] := "(" <> leanText[term, scope] <> " : " <> leanText[type, scope] <> ")"

leanText[With[{Set[name_, value_]}, body_], scope_Association] := Block[{identifier = freshIdentifier[HoldComplete[name], scope]},
    "(let " <> identifier <> " := " <> leanText[value, scope] <> "; " <> leanText[body, Append[scope, HoldComplete[name] -> identifier]] <> ")"
]

leanText[Part[structure_, index_Integer], scope_Association] := "(" <> leanText[structure, scope] <> ")." <> ToString[index]

(* levelText puts a compound level in parentheses itself *)
leanText[TypeUniverse[level_], scope_Association] := Replace[levelText[level], {"0" -> "Prop", "1" -> "Type", other_ :> "Sort " <> other}]

(* Re-elaborating a literal nested in OfNat.ofNat as source notation
   would add another instance and another literal at every step. *)
(* A raw Lean expression may already apply OfNat.ofNat to this argument.
   Re-elaborating a second numeral can hide the literal from omega. *)
leanText[n_Integer, scope_Association] := If[TrueQ[$interactiveHeader] || TrueQ[$rawTacticImport], "(nat_lit " <> IntegerString[n] <> ")", "(" <> ToString[n] <> " : Nat)"]

leanText[Construct[head_, arguments___], scope_Association] := applicationText[HoldComplete[head], HoldComplete /@ Unevaluated[{arguments}], scope]

leanText[Subscript[constant_, levels___], scope_Association] := "@" <> leanName[HoldComplete[constant]] <> constantLevelSuffix[HoldComplete[constant], HoldComplete /@ Unevaluated[{levels}]]

leanText[InductiveRecursor[inductive_], scope_Association] := "@" <> leanName[HoldComplete[InductiveRecursor[inductive]]]

leanText[name : (_Symbol | _String), scope_Association] := Lookup[scope, HoldComplete[name], "@" <> leanName[HoldComplete[name]]]

leanText[head_[arguments___], scope_Association] := applicationText[HoldComplete[head], HoldComplete /@ Unevaluated[{arguments}], scope]

leanText[other_, scope_Association] := bridgeFailure["UnsupportedTerm", "`1` cannot be written as Lean source.", {HoldForm[other]}]

heldLeanText[HoldComplete[term_], scope_Association] := leanText[term, scope]

(* a constant or a variable takes @; any other head is parenthesized *)

(* Lean tactics such as omega recognize the overloaded arithmetic
   operations. Use the same notation as the user's proof, then compare
   its elaborated proposition with the original TypeTheory goal. *)
$naturalOperations = <|HoldComplete[Plus] -> "+", HoldComplete[Times] -> "*", HoldComplete[Subtract] -> "-", HoldComplete[Power] -> "^"|>

applicationText[head_HoldComplete, {x_, y_}, scope_Association] /; (TrueQ[$renderGoal] || ($exportProofStyle === "Tactics" && ! TrueQ[$assignmentSyntax])) && KeyExistsQ[$naturalOperations, head] && ! KeyExistsQ[scope, head] := "((" <> heldLeanText[x, scope] <> " : Nat) " <> $naturalOperations[head] <> " (" <> heldLeanText[y, scope] <> " : Nat))"

(* The argument list includes implicit parameters too. Lean accepts
   @name but rejects @(fun ...). Give a computed function a local name
   so elaboration cannot silently supply an extra implicit argument. *)
explicitApplication[function_String, arguments_String, scope_Association] := Block[{name},
    If[StringStartsQ[function, "@"], Return["(" <> function <> arguments <> ")", Block]];
    If[! StringStartsQ[function, "("], Return["(@" <> function <> arguments <> ")", Block]];
    name = freshIdentifier[HoldComplete["leanLinkApply"], scope];
    While[StringContainsQ[arguments, "@" <> name] || MemberQ[Values[scope], name], name = name <> "'"];
    "(let " <> name <> " := " <> function <> "; @" <> name <> arguments <> ")"
]

applicationText[head_HoldComplete, arguments_List, scope_Association] := explicitApplication[
    headText[head, scope],
    StringJoin[Function[argument, " " <> argumentText[argument, scope]] /@ arguments],
    scope
]

(* Sort u is two words, so as an argument it is parenthesized; every other term is one word or comes
   parenthesized already *)

argumentText[argument_HoldComplete, scope_Association] := Replace[heldLeanText[argument, scope], text_String /; StringStartsQ[text, "Sort "] :> "(" <> text <> ")"]

headText[HoldComplete[Subscript[constant_, levels___]], scope_Association] := "@" <> leanName[HoldComplete[constant]] <> constantLevelSuffix[
    HoldComplete[constant],
    HoldComplete /@ Unevaluated[{levels}]
]

headText[HoldComplete[name : (_Symbol | _String | InductiveRecursor[_])], scope_Association] := Lookup[scope, HoldComplete[name], "@" <> leanName[HoldComplete[name]]]

headText[head_HoldComplete, scope_Association] := "(" <> heldLeanText[head, scope] <> ")"

(* (x : A) -> (y : B) -> body, or fun (x : A) (y : B) => body, with each binder named in turn *)

binderChain[binders_List, body_HoldComplete, scope_Association, separator_String, opener_String, arrow_String] := Block[{folded = Fold[addBinderText, {{}, scope}, binders]},
    "(" <> opener <> StringRiffle[First[folded], separator] <> " " <> arrow <> " " <> heldLeanText[body, Last[folded]] <> ")"
]

addBinderText[{texts_List, scope_Association}, binder_HoldComplete] := Block[{parts = binderParts[binder], identifier},
    identifier = freshIdentifier[parts["Name"], scope];
    {Append[texts, bracketed[leanBinderKind[parts], identifier <> " : " <> heldLeanText[parts["Type"], scope]]], Append[scope, parts["Name"] -> identifier]}
]

(* every application is explicit, so an instance-implicit binder whose type Lean has as no class may be an
   implicit one *)

leanBinderKind[parts_Association] := If[parts["Kind"] === "InstanceImplicit" && ! TrueQ[$rawTacticImport] && ! leanClassQ[resultHead[parts["Type"]]], "Implicit", parts["Kind"]]

binderParts[HoldComplete[Typed[name_, type_]]] := <|"Name" -> HoldComplete[name], "Type" -> HoldComplete[type], "Kind" -> "Explicit"|>

binderParts[HoldComplete[Annotation[Typed[name_, type_], kind_String]]] := <|"Name" -> HoldComplete[name], "Type" -> HoldComplete[type], "Kind" -> kind|>

(* TypeTheory 0.8 reads implicit binders back as TypedImplicit *)
binderParts[HoldComplete[TypedImplicit[name_, type_]]] := <|"Name" -> HoldComplete[name], "Type" -> HoldComplete[type], "Kind" -> "Implicit"|>

binderParts[HoldComplete[other_]] := bridgeFailure["UnsupportedBinder", "`1` cannot be written as a Lean binder.", {HoldForm[other]}]

bracketed["Explicit", text_String] := "(" <> text <> ")"

bracketed["Implicit", text_String] := "{" <> text <> "}"

bracketed["InstanceImplicit", text_String] := "[" <> text <> "]"

bracketed["StrictImplicit", text_String] := "{{" <> text <> "}}"

(* === Universe levels as Lean source === *)

levelSuffix[levels_List] := ".{" <> StringRiffle[Function[level, heldLevelText[level]] /@ levels, ", "] <> "}"

constantLevelSuffix[constant_HoldComplete, levels_List] := If[MemberQ[$declaredInductive, constant], "", levelSuffix[levels]]

$declaredInductive = {}

SetAttributes[levelText, HoldFirst]

levelText[n_Integer] := ToString[n]

levelText[Plus[level_, k_Integer]] := "(" <> levelText[level] <> "+" <> ToString[k] <> ")"

levelText[Max[first_, rest__]] := "(max " <> levelText[first] <> " " <> levelText[Max[rest]] <> ")"

levelText[Max[level_]] := levelText[level]

levelText[ImpredicativeMaximum[first_, second_]] := "(imax " <> levelText[first] <> " " <> levelText[second] <> ")"

levelText[name : (_Symbol | _String)] := Lookup[
    $universeNames,
    HoldComplete[name],
    bridgeFailure["UnsupportedLevel", "The universe level `1` is not a parameter of the declaration.", {HoldForm[name]}]
]

levelText[other_] := bridgeFailure["UnsupportedLevel", "`1` cannot be written as a Lean universe level.", {HoldForm[other]}]

heldLevelText[HoldComplete[level_]] := levelText[level]

(* === Notation for constants imported from Lean === *)

(* A statement imported from Lean reads in Lean's names, "Eq"["HMod.hMod"["a", "b"], "OfNat.ofNat"[0]]. TypeTheory draws
   a constant by a MakeBoxes rule given for it, so these rules draw the common ones as the Wolfram Language writes
   them, a mod b == 0. The whole term is rewritten, held, before it is drawn: an operand drawn by a rule of its own
   would not get the parentheses its operator needs, as (a + b) * c. Only the display changes. Since TypeTheory 0.45 a
   constant with a rule, applied to a function, gives the rule the function, so Exists has one too. *)

(* A natural number literal: an integer, or, where TypeTheory shows types on mouseover, as in a notebook since TypeTheory
   0.48, the integer with its type's tooltip, a head of TypeTheory's applied to it and the tooltip's RawBoxes. Since
   TypeTheory 0.61, delaboration also keeps Lean typeclass instances as trailing named rules ("self" -> ...). *)
$leanLiteral = _Integer | _Symbol[_Integer, _RawBoxes]

$leanNamedArg = (Verbatim[Rule] | RightArrow)[_String | _Symbol, _] | _Symbol[(Verbatim[Rule] | RightArrow)[_String | _Symbol, _], _RawBoxes]

$leanNotationRules = {
    "Eq"[a_, b_, $leanNamedArg ...] :> Equal[a, b],
    "Ne"[a_, b_, $leanNamedArg ...] :> Unequal[a, b],
    "LT.lt"[a_, b_, $leanNamedArg ...] :> Less[a, b],
    "LE.le"[a_, b_, $leanNamedArg ...] :> LessEqual[a, b],
    "GT.gt"[a_, b_, $leanNamedArg ...] :> Greater[a, b],
    "GE.ge"[a_, b_, $leanNamedArg ...] :> GreaterEqual[a, b],
    ("HAdd.hAdd" | "Nat.add")[a_, b_, $leanNamedArg ...] :> Plus[a, b],
    ("HSub.hSub" | "Nat.sub")[a_, b_, $leanNamedArg ...] :> Plus[a, Times[-1, b]],
    ("HMul.hMul" | "Nat.mul")[a_, b_, $leanNamedArg ...] :> Times[a, b],
    ("HDiv.hDiv" | "Nat.div")[a_, b_, $leanNamedArg ...] :> Times[a, Power[b, -1]],
    ("HMod.hMod" | "Nat.mod")[a_, b_, $leanNamedArg ...] :> leanModulo[a, b],
    ("HPow.hPow" | "Nat.pow")[a_, b_, $leanNamedArg ...] :> Power[a, b],
    "Neg.neg"[a_, $leanNamedArg ...] :> Times[-1, a],
    "OfNat.ofNat"[n : $leanLiteral, $leanNamedArg ...] :> n,
    "Nat.succ"[n_, $leanNamedArg ...] :> Plus[n, 1],
    "And"[a_, b_, $leanNamedArg ...] :> And[a, b],
    "Or"[a_, b_, $leanNamedArg ...] :> Or[a, b],
    "Not"[a_, $leanNamedArg ...] :> Not[a],
    "Iff"[a_, b_, $leanNamedArg ...] :> Equivalent[a, b],
    "Exists"[Verbatim[Function][{Verbatim[Typed][variable_, type_]}, body_], $leanNamedArg ...] :> leanExists[variable, type, body]
}

$leanNotationHeads = {
    "Eq", "Ne", "LT.lt", "LE.le", "GT.gt", "GE.ge", "HAdd.hAdd", "Nat.add", "HSub.hSub", "Nat.sub", "HMul.hMul", "Nat.mul", "HDiv.hDiv", "Nat.div", "HMod.hMod", "Nat.mod", "HPow.hPow",
    "Nat.pow", "Neg.neg", "OfNat.ofNat", "Nat.succ", "And", "Or", "Not", "Iff", "Exists"
}

(* the term with its Lean constants rewritten, or the term as it is when no rule applies, as for a constant given
   other arguments than its notation takes *)
leanNotation[held_HoldComplete] := held //. $leanNotationRules

(* A rule for each head, with the head written out and the test on the right: TypeTheory finds the constants that have
   a notation by rules of the form MakeBoxes[head[...], form] *)
Scan[
    Function[head,
        MakeBoxes[head[arguments___], form : StandardForm | TraditionalForm] := With[{rewritten = leanNotation[HoldComplete[head[arguments]]]},
            Replace[rewritten, HoldComplete[term_] :> MakeBoxes[term, form]] /; TrueQ[$LeanNotation] && rewritten =!= HoldComplete[head[arguments]]
        ]
    ],
    $leanNotationHeads
]

(* an existential with its variable and the variable's type below the quantifier, as TypeTheory draws ForAll *)
MakeBoxes[leanExists[variable_, type_, body_], form_] := RowBox[{SubscriptBox["\[Exists]", RowBox[{MakeBoxes[variable, form], "\[Colon]", MakeBoxes[type, form]}]], MakeBoxes[body, form]}]

(* a mod b, an operand that is not one token in parentheses *)
MakeBoxes[leanModulo[a_, b_], form_] := RowBox[{moduloOperand[MakeBoxes[a, form]], " ", "mod", " ", moduloOperand[MakeBoxes[b, form]]}]

moduloOperand[boxes_RowBox] := RowBox[{"(", boxes, ")"}]

moduloOperand[boxes_] := boxes

If[! ValueQ[$LeanNotation], $LeanNotation = True]

End[];

EndPackage[];
