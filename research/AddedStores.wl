(* What a store adds to a shared base, for BridgeChecks.wl, which saves it, and RecheckStores.wls, and what both
   read of a store. Needs TypeTheory. *)
addedConstants[env_, base_] := Drop[WolframInstitute`TypeTheory`PackageScope`environmentNames[env], Length[base]];
constantName[HoldComplete[name_String]] := name;
constantName[HoldComplete[name_Symbol]] := Context[name] <> SymbolName[Unevaluated[name]];
constantName[name_] := ToString[name, InputForm];
addedNames[env_, base_] := constantName /@ addedConstants[env, base];

(* env[name] would give a declaration as it is read, without its implicit arguments. A constructor gives its type's. *)
addedDeclarations[env_, base_] := DeleteDuplicates[WolframInstitute`TypeTheory`PackageScope`declarationOf[env, #, "Exact"]& /@ addedConstants[env, base]];

(* A hash of the names and records added, without the names of bound variables: declarations do not keep all of those, as a
   definition's type can have them from its source, and the kernel does not look at them. Every other part counts. *)
addedHash[env_, base_] := namelessHash[
    KeyDrop[WolframInstitute`TypeTheory`PackageScope`constantRecord[env, #], {"Annotation", "Tactics"}]& /@ AssociationMap[Identity, addedConstants[env, base]]
];
namelessHash[records_] := Hash[
    BinarySerialize[Replace[
        records,
        (binder : WolframInstitute`TypeTheory`PackageScope`dependentFunctionType | WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction |
            WolframInstitute`TypeTheory`PackageScope`localDefinition)[_HoldComplete, parts___] :> binder[HoldComplete[], parts],
        {0, Infinity}
    ]],
    "SHA256", "HexString"
];
(* the same of one constant's record, or of some parts of it *)
recordHash[env_, name_] := namelessHash[KeyDrop[WolframInstitute`TypeTheory`PackageScope`constantRecord[env, name], {"Annotation", "Tactics"}]];
recordHash[env_, name_, parts__] := namelessHash[KeyTake[WolframInstitute`TypeTheory`PackageScope`constantRecord[env, name], {parts}]];

(* A slice of merge_slices.py --extra, imported over a shared base that has what it uses: the base's own constants are the Lean
   ones of their names, which merge_slices.py compared, and every declaration is checked over them. It stays a slice beside the
   additions: written as declarations, Lean's proofs would lose what their terms share. Needs LeanLink's translation. *)
importExtra[base_, path_] := Block[{slice = BinaryDeserialize[ReadByteArray[path]], names = Wolfram`LeanLink`Private`$libraryLeanNames, here, new},
    here = Select[Complement[Keys[slice["Constants"]], Values[names]], KeyExistsQ[base, #]&];
    If[AnyTrue[slice["Order"], First[slice["Constants"][#]] === "axiom"&] || IntersectingQ[here, slice["Order"]], Print["FAILED the extra slice has axioms, or what the base has"]; Exit[3]];
    new = Wolfram`LeanLink`Private`importExportSlice[slice, base, Join[names, Association[With[{name = #}, HoldComplete[name] -> name]& /@ here]]];
    If[Head[new] =!= TypeTheoryEnvironment, Print["FAILED ", If[FailureQ[new], {First[new], StringTake[new["Message"], UpTo[400]]}, Head[new]]]; Exit[3]];
    new
];

(* The text of a type, or of a theorem's statement, never evaluated: many statements would evaluate to True. Variables of a
   package's private context are written without it. *)
typeText[name_, env_] := StringDelete[
    StringTake[ToString[Extract[TypeTheoryType[name, env], 1, HoldComplete], InputForm, PageWidth -> Infinity], {14, -2}],
    RegularExpression["([A-Za-z$][A-Za-z0-9$]*`)+Private`"]
];

(* The names of the constants that some records mention, in any part or in one. *)
mentionedNames[env_, constants_, part_ : All] := DeleteDuplicates[Cases[
    With[{record = WolframInstitute`TypeTheory`PackageScope`constantRecord[env, #]}, If[part === All, record, record[part]]]& /@ constants,
    WolframInstitute`TypeTheory`PackageScope`constantReference[name_HoldComplete, ___] :> constantName[name],
    {0, Infinity}
]];

(* What a function of the Wolfram Language is at arguments of given types, as TypeTheory's elaborator settles it: a definition that
   applies the head to variables of these types has the whole type, and its value the constant the head stands for there. head is
   HoldComplete[f] and domain a list of HoldComplete[type]; the result is held text, or a Failure. *)
signatureOf[env_, head : HoldComplete[_], domain : {HoldComplete[_] ..}] := Block[{variables = Table[Unique["x"], Length[domain]], term, probe, value},
    term = Replace[
        {Flatten[HoldComplete @@ MapThread[Function[{x, type}, Replace[type, HoldComplete[d_] :> HoldComplete[Typed[x, d]]]], {variables, domain}]], head, HoldComplete @@ variables},
        {HoldComplete[binders__], HoldComplete[f_], HoldComplete[x__]} :> HoldComplete[Function[{binders}, f[x]]]
    ];
    probe = Quiet[Replace[term, HoldComplete[t_] :> TypeTheoryEnvironment[env, {TypeTheoryDefinition["signature probe", t]}]]];
    If[! MatchQ[probe, _TypeTheoryEnvironment], Return[Failure["NoSignature", <|"Head" -> head, "Domain" -> domain|>], Block]];
    value = WolframInstitute`TypeTheory`PackageScope`constantRecord[probe, HoldComplete["signature probe"]]["Value"];
    <|
        "Type" -> typeText["signature probe", probe],
        "Declaration" -> Replace[
            value //. {WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction[_, _, body_, ___] :> body, WolframInstitute`TypeTheory`PackageScope`application[f_, __] :> f},
            {WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[c_], ___] :> constantName[HoldComplete[c]], _ -> None}
        ]
    |>
];

(* the types of the arguments in the type of a function, and the text of a held expression *)
arguments[HoldComplete[a_ -> b_]] := Prepend[arguments[HoldComplete[b]], HoldComplete[a]];
arguments[_] := {};
heldText[HoldComplete[e_]] := ToString[Unevaluated[e], InputForm, PageWidth -> Infinity];

(* Whether a statement, as typeText writes it, has a condition: an implication, or a variable whose type is a proposition. A
   function's type is data where its values' type is, so a variable of type NonNegativeIntegers -> (n == 0) is a condition. *)
dataTypeQ[HoldComplete[TypeSpecifier[type_]]] := dataTypeQ[HoldComplete[type]];
dataTypeQ[HoldComplete[_ -> type_]] := dataTypeQ[HoldComplete[type]];
dataTypeQ[HoldComplete[Verbatim[RepeatedNull][type_]]] := dataTypeQ[HoldComplete[type]];
dataTypeQ[HoldComplete[Typed[type_, _]]] := dataTypeQ[HoldComplete[type]];
dataTypeQ[type_] := MatchQ[type, HoldComplete[NonNegativeIntegers | Integers | Rationals | "Int" | "Rat" | _List | _CartesianProductType | _Subtype | _TypeUniverse | "sequenceOf"[_]]];
conditionalQ[statement_HoldComplete] := ! FreeQ[statement, Implies] || ! AllTrue[Cases[statement, Typed[_, type_] :> HoldComplete[type], Infinity], dataTypeQ];
