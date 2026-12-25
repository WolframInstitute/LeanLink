(* The store of a bridge script and its checks: a Mathlib slice over TypeTheory's "NumberTheory", and define, prove and
   refuse, which add to store and count in $bad whatever is not as expected.
   - A declaration counts only where the new store holds it and nothing else new.
   - A theorem's axiom closure must be an association of the axioms Lean's own library assumes, whatever the slice is.
     Only with the word conditional on the command line, before the slice, may a closure have the slice's axioms too, for a
     quick run on a slice of statements: such a slice can hold any axiom, so the run proves nothing by itself, and its
     lines say "conditional".
   - A false statement must be refused as a type mismatch, not in another way.
   With BRIDGE_SAVE in the environment, a path and the start of the file names, finish saves what a strict run without
   problems proved: a script that starts again from an earlier store, to read a symbol with another number of arguments,
   ends with several stores, and each is saved, as PATH-1.wxf and PATH-1.tte and so on, with PATH-index.json. The index has
   each store's theorems, with their statements and axioms. BRIDGE_TARGETS, names of theorems with commas between them, asks
   for only the stores that have one of them. RecheckStores.wls checks the files again in a new kernel.
   In place of a slice a script takes the index SharedBase.wls saves, a store of a slice's declarations alone. It then saves
   only what it adds to that store, as PATH-1.wxf, a list of declarations. BRIDGE_EXTRA names a slice of merge_slices.py --extra,
   of Lean declarations the script needs and the shared base has not; the additions are then over those too.
   The index NativeLayer.wls saves can stand there as well: a shared base with the theorems about TypeTheory's own functions
   on it. native, which a script loads the files of those theorems with, then proves nothing again: it looks that the layer has
   what the files prove, as they are now. A name the store has is never proved or defined a second time. *)
Scan[PacletDirectoryLoad, {Environment["TYPETHEORY_DIR"], Environment["LEANLINK_DIR"]}];
Needs["WolframInstitute`TypeTheory`"]; Needs["Wolfram`LeanLink`"];
Get[Wolfram`LeanLink`Private`$typeTheoryTranslationFile];
Get[FileNameJoin[{DirectoryName[$InputFileName], "AddedStores.wl"}]];

$bridgeChecks = $InputFileName;
$bad = 0;
$standardAxioms = {"propositionalExtensionality", "quotientSoundness", "choice"};
storeQ[r_] := MatchQ[r, TypeTheoryEnvironment[_Symbol]];
base = TypeTheoryEnvironment["NumberTheory"];

(* the store of a slice, or the one an index of saved stores has, of a strict run: SharedBase.wls's or NativeLayer.wls's *)
refuseIndex[path_, what_] := (Print["FAILED ", FileNameTake[path], ": ", what]; Exit[3]);
readIndex[path_] := Block[{index = Quiet[Import[path, "RawJSON"]], folder = DirectoryName[path], entry, file, under, shared, t, r},
    If[! AssociationQ[index], refuseIndex[path, "it is not an index"]];
    If[index["TypeTheory"] =!= PacletObject["WolframInstitute/TypeTheory"]["Version"], refuseIndex[path, "another TypeTheory saved it"]];
    If[Lookup[index, "BaseHash", $baseHash] =!= $baseHash, refuseIndex[path, "it is over another NumberTheory"]];
    If[Length[index["Stores"]] =!= 1, refuseIndex[path, "it has several stores"]];
    entry = First[index["Stores"]]; file = FileNameJoin[{folder, entry["Files"][[1, "File"]]}];
    If[fileSHA256[file] =!= entry["Files"][[1, "SHA256"]], refuseIndex[path, "another file: " <> file]];
    If[ ! KeyExistsQ[index, "SharedBase"],
        {t, r} = AbsoluteTiming[TypeTheoryEnvironment[File[file]]];
        If[! storeQ[r] || Information[r, "Provenance"]["Hash"] =!= entry["Hash"], refuseIndex[path, r]];
        Print["read over NumberTheory: ", Length[r], " constants, ", Round[t, 0.1], " s, checked by the strict run that saved them and not again"];
        Return[r, Block]
    ];
    If[KeyExistsQ[index, "Layer"] && index["Layer"] =!= "native", refuseIndex[path, "only a native layer or one script goes under other scripts"]];
    shared = FileNameJoin[{folder, index["SharedBase", "File"]}];
    If[fileSHA256[shared] =!= index["SharedBase", "SHA256"], refuseIndex[path, "it is over another base: " <> shared]];
    under = readIndex[shared];
    If[ KeyExistsQ[index, "Extra"],
        If[fileSHA256[FileNameJoin[{folder, index["Extra", "File"]}]] =!= index["Extra", "SHA256"], refuseIndex[path, "another extra slice"]];
        under = importExtra[under, FileNameJoin[{folder, index["Extra", "File"]}]]
    ];
    {t, r} = AbsoluteTiming[TypeTheoryEnvironment[under, BinaryDeserialize[ReadByteArray[file]]]];
    If[! storeQ[r] || addedHash[r, under] =!= entry["AddedHash"], refuseIndex[path, r]];
    If[index["Layer"] === "native", $native = Join[index, <|"Names" -> Join @@ Lookup[index["Sources"], "Names"]|>], $after = StringDelete[FileNameTake[path], "-index.json"]];
    Print["read over that: ", Length[r] - Length[under], " constants of ", If[$after === None, "the native layer", $after], ", ", Round[t, 0.1], " s, checked again"];
    r
];
$baseHash = WolframInstitute`TypeTheory`PackageScope`environmentContentHash[base];
$native = <||>;
importStore[path_String] /; StringEndsQ[path, "-index.json"] := Block[{r = readIndex[path], t},
    $conditional = False; $sliceAxioms = {};
    If[StringQ[Environment["BRIDGE_EXTRA"]], t = Length[r]; r = importExtra[r, Environment["BRIDGE_EXTRA"]]; Print["checked over the shared base: ", Length[r] - t, " more constants, strict"]];
    $sharedBase = r;
    follow[r, r, {}]; r
];
importStore[path_String] := Block[{slice = BinaryDeserialize[ReadByteArray[path]], t, r},
    $conditional = MemberQ[$ScriptCommandLine, "conditional"];
    $sliceAxioms = Keys[Select[slice["Constants"], First[#] === "axiom"&]];
    {t, r} = AbsoluteTiming[Wolfram`LeanLink`Private`importExportSlice[slice, base, Wolfram`LeanLink`Private`$libraryLeanNames]];
    If[! storeQ[r], Print["FAILED ", If[FailureQ[r], {First[r], StringTake[r["Message"], UpTo[400]]}, Head[r]]]; Exit[3]];
    Print["checked over NumberTheory: ", Length[r], " constants, ", Round[t, 0.1], " s", If[$conditional, ", CONDITIONAL on the slice's axioms", ", strict"]];
    follow[r, r, {}]; r
];

(* The theorems of a file of this folder about TypeTheory's own functions, or the named ones alone. Without a native layer they are
   proved here, once in a line of stores. With one they must be in it, made from this very file, and nothing is proved. *)
$sources = <||>;
sourceNames[file_] := Lookup[Lookup[$sources, file, <||>], "Names", {}];
native[file_, names_ : All] := Block[{path = FileNameJoin[{DirectoryName[$bridgeChecks], file}], source, wanted, found, before = store, nested = $sources},
    If[ $native =!= <||>,
        source = SelectFirst[$native["Sources"], #["File"] === file&, <||>];
        If[source === <||> || source["SHA256"] =!= fileSHA256[path], Print["FAILED the native layer is not made from this ", file]; Exit[3]];
        If[If[names === All, source["Partial"], ! SubsetQ[source["Names"], names]], Print["FAILED the native layer has only a part of ", file]; Exit[3]];
        Print["reused   ", If[names === All, Length[source["Names"]], Length[names]], " of ", file];
        Return[Null, Block]
    ];
    If[ names === All,
        If[sourceNames[file] =!= {} && ! $sources[file]["Partial"] && AllTrue[sourceNames[file], KeyExistsQ[store, #]&], Return[Null, Block]];
        Get[path],
        wanted = Select[names, ! (MemberQ[sourceNames[file], #] && KeyExistsQ[store, #])&];
        found = Cases[ReadList[path, Hold[Expression]], h : Hold[(prove | proveChain | define)[name_String, __]; Null] /; MemberQ[wanted, name] :> h];
        If[Length[found] =!= Length[wanted], Print["FAILED ", file, " does not have all of ", wanted]; Exit[3]];
        Scan[ReleaseHold, found]
    ];
    (* those of the files this one loads are theirs *)
    found = Complement[addedNames[store, before], Join @@ (sourceNames /@ Complement[Keys[$sources], Keys[nested]])];
    $sources[file] = <|"File" -> file, "SHA256" -> fileSHA256[path], "Partial" -> names =!= All, "Names" -> Union[sourceNames[file], found]|>
];

(* What a script of this folder proves, for one that goes on from it. Without an index the script's declarations are made here,
   all but its finish, or of its theorems, definitions and refusals only the named ones. The command line's index can be that
   script's own instead, saved over a native layer: then it has them. *)
after[file_, names_ : All] := Block[{path = FileNameJoin[{DirectoryName[$bridgeChecks], file}], held, found},
    If[ $after =!= None,
        If[$after =!= FileBaseName[file], Print["FAILED the index is of ", $after, ", not of ", file]; Exit[3]];
        Return[Null, Block]
    ];
    held = Select[ReadList[path, Hold[Expression]], FreeQ[#, finish | importStore | $InputFileName | PacletDirectoryLoad]&];
    If[ names =!= All,
        found = Cases[held, Hold[(prove | proveChain | define | refuse)[name_String, __] | (prove | proveChain | define | refuse)[name_String, __]; Null] :> name];
        If[! SubsetQ[found, names], Print["FAILED ", file, " does not have all of ", names]; Exit[3]];
        held = DeleteCases[held, Hold[(prove | proveChain | define | refuse)[name_String, __] | (prove | proveChain | define | refuse)[name_String, __]; Null] /; ! MemberQ[names, name]]
    ];
    Scan[ReleaseHold, held]
];
$after = None;

(* a theorem whose proof is a chain of equalities; everything stays held, as proofs have parts of terms in them *)
SetAttributes[{chain, proveChain}, HoldAll];
chain[proof_] := Hold[proof];
chain[first_, rest__] := Replace[chain[rest], Hold[r_] :> Hold["equalityTransitivity"[first, r]]];
proveChain[name_, statement_, binders_, steps__] := Replace[chain[steps], Hold[proof_] :> prove[name, statement, Function[binders, proof]]];

(* the store with definitions read from PureMath added *)
readStore[env_, definitions_] := With[{r = TypeTheoryEnvironment[env, definitions]}, If[! storeQ[r], Print["FAILED ", r]; Exit[3]]; follow[env, r, {}]; r];

(* the last store of each line of stores, and the theorems of every store by its symbol's name, which keeps no store alive *)
$lastStores = {}; $storeTheorems = <||>;
storeName[TypeTheoryEnvironment[s_Symbol]] := SymbolName[Unevaluated[s]];
follow[old_, new_, theorems_] := (
    $storeTheorems[storeName[new]] = Join[Lookup[$storeTheorems, storeName[old], {}], theorems];
    $lastStores = Append[DeleteCases[$lastStores, old | new], new]
);

SetAttributes[{define, prove, refuse, attempt}, HoldAll];
attempt[declaration_] := Quiet[TypeTheoryEnvironment[store, {declaration}]];
addedQ[r_, name_] := storeQ[r] && KeyExistsQ[r, name] && ! KeyExistsQ[store, name] && Length[r] === Length[store] + 1;
problem[name_, r_] := ($bad++; Print["PROBLEM  ", name, "  ", If[FailureQ[r], {First[r], StringTake[ToString[r["Message"]], UpTo[8000]]}, r]]);

(* Where TypeTheory finds no reading of a term by its type, as for GCD[h[["element"]], 1] == 1, it takes the term as an expression that
   nothing evaluates, and the equality as one of expressions. The statement prints as before, so it is refused here. *)
aboutExpressionsQ[env_, name_] := MemberQ[mentionedNames[env, {HoldComplete[name]}, "Type"], name1_ /; StringEndsQ[name1, "Expressions"]];

collision[name_] := problem[name, If[MemberQ[Lookup[$native, "Names", {}], name], "COLLISION with the native layer", "COLLISION with an earlier declaration"]];
define[name_, term_] := With[{r = If[! KeyExistsQ[store, name], attempt[TypeTheoryDefinition[name, term]]]}, Which[KeyExistsQ[store, name], collision[name], addedQ[r, name], follow[store, r, {}]; store = r; Print["defined  ", name], True, problem[name, r]]];

prove[name_, statement_, proof_] := Block[{r, closure, others},
    If[KeyExistsQ[store, name], Return[collision[name], Block]];
    r = attempt[TypeTheoryTheorem[name, statement, proof]];
    If[! addedQ[r, name], Return[problem[name, r], Block]];
    If[aboutExpressionsQ[r, name], Return[problem[name, "a statement about unevaluated expressions: give its parts their types"], Block]];
    closure = TypeTheoryAxiomClosure[TypeTheoryTerm[name, r]];
    If[! AssociationQ[closure], Return[problem[name, closure], Block]];
    others = Complement[Keys[closure], $standardAxioms];
    If[! If[$conditional, SubsetQ[$sliceAxioms, others], others === {}], Return[problem[name, {"axioms", others}], Block]];
    follow[store, r, {<|"Name" -> name, "Axioms" -> Keys[closure]|>}];
    store = r;
    Print[If[others === {}, "proved   ", "conditional  "], name, "  axioms: ", Intersection[Keys[closure], $standardAxioms], If[others === {}, "", "  assuming " <> ToString[Length[others]] <> " axioms of the slice"]]
];

refuse[name_, statement_, proof_] := With[{r = attempt[TypeTheoryTheorem[name, statement, proof]]},
    If[MatchQ[r, Failure["TypeMismatch", _]], Print["refused  ", name, "  TypeMismatch"], problem[name <> " (not refused as a type mismatch)", r]]
];

finish[] := (
    Print[Which[$bad > 0, ToString[$bad] <> " PROBLEMS", $conditional, "CONDITIONAL RUN AS EXPECTED, NOT A PROOF", True, "ALL AS EXPECTED"]];
    If[StringQ[Environment["BRIDGE_SAVE"]], If[$bad > 0 || $conditional, Print["NOTHING SAVED"], saveStores[Environment["BRIDGE_SAVE"]]]];
    Exit[Min[$bad, 1]]
);

$indexFields = <||>;
saveFailed[what__] := (Print["SAVING FAILED ", what]; Exit[4]);
fileSHA256[file_] := FileHash[file, "SHA256", All, "HexString"];
statementText[name_, env_] := If[MatchQ[TypeTheoryType[name, env], _TypeTheoryTerm], typeText[name, env], saveFailed[name, " has no statement"]];

$versions = <|
    "TypeTheory" -> PacletObject["WolframInstitute/TypeTheory"]["Version"],
    "Base" -> "NumberTheory",
    "BaseHash" -> $baseHash,
    "Mathlib" -> "v4.36.0",
    "MathlibRevision" -> "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
    "Lean" -> "4.36.0"
|>;
(* no file of a failed index: a run that goes on later takes a script with an index for done *)
saveIndex[file_, index_] := With[{text = ExportString[index, "RawJSON"]},
    If[! StringQ[text] || ! AssociationQ[Quiet[ImportByteArray[StringToByteArray[text, "ISO8859-1"], "RawJSON"]]], saveFailed["the index is not JSON: ", file]];
    Export[file, StringToByteArray[text, "ISO8859-1"], "Binary"];
    If[! AssociationQ[Quiet[Import[file, "RawJSON"]]], saveFailed["the index does not read back: ", file]]
];

saveStores[path_] := Block[{targets, chosen, index = path <> "-index.json"},
    targets = Replace[Environment["BRIDGE_TARGETS"], {names_String :> StringSplit[names, ","], _ -> All}];
    chosen = If[targets === All, $lastStores, Select[$lastStores, IntersectingQ[Lookup[$storeTheorems[storeName[#]], "Name"], targets]&]];
    If[targets =!= All && ! SubsetQ[Flatten[Lookup[$storeTheorems[storeName[#]], "Name"]& /@ chosen], targets], saveFailed["not every target is proved: ", targets]];
    If[chosen === {}, saveFailed["no store to save"]];
    If[FileNames[FileNameTake[path] <> "-" ~~ (DigitCharacter .. ~~ (".wxf" | ".tte")) | "index.json", DirectoryName[path]] =!= {}, saveFailed["there are files of this name: ", path]];
    saveIndex[index, <|
        If[storeQ[$sharedBase], "SharedBase", "Slice"] -> <|"File" -> FileNameTake[Last[$ScriptCommandLine]], "SHA256" -> fileSHA256[Last[$ScriptCommandLine]]|>,
        If[storeQ[$sharedBase] && StringQ[Environment["BRIDGE_EXTRA"]], "Extra" -> <|"File" -> FileNameTake[Environment["BRIDGE_EXTRA"]], "SHA256" -> fileSHA256[Environment["BRIDGE_EXTRA"]]|>, Nothing],
        $versions,
        $indexFields,
        "Stores" -> MapIndexed[If[storeQ[$sharedBase], saveAdded, saveStore][path <> "-" <> ToString[First[#2]], #1]&, chosen]
    |>];
    Print["saved ", Length[chosen], " of ", Length[$lastStores], " stores: ", index]
];

(* every file must read back as the store that was checked: the same constants, and one hash of all the records, which is made
   again from the records of a .wxf, but is what the header says for a .tte. SharedBase.wls
   saves no .tte here: at 53,000 constants it takes over 25 minutes, and SharedTTE.wls makes it from the .wxf. *)
$saveTTE = True;
saveStore[path_, env_] := Block[{files = {path <> ".wxf", If[$saveTTE, path <> ".tte", Nothing]}, read, hashes},
    If[Export[First[files], env] =!= File[First[files]], saveFailed[First[files]]];
    If[$saveTTE && Export[Last[files], env, "TTE"] =!= Last[files], saveFailed[Last[files]]];
    read = TypeTheoryEnvironment[File[#]]& /@ files;
    If[! AllTrue[read, storeQ[#] && Keys[#] === Keys[env]&], saveFailed["other constants read back: ", path]];
    hashes = Information[#, "Provenance"]["Hash"]& /@ read;
    If[! AllTrue[hashes, StringQ] || Union[hashes] =!= {WolframInstitute`TypeTheory`PackageScope`environmentContentHash[env]}, saveFailed["the files have other hashes: ", hashes]];
    Print["saved  ", FileNameTake[path], "  ", Length[env], " constants, ", Length[$storeTheorems[storeName[env]]], " theorems"];
    <|
        "Files" -> (<|"File" -> FileNameTake[#], "SHA256" -> fileSHA256[#]|>& /@ files),
        "Constants" -> Length[env],
        "Hash" -> First[hashes],
        "Theorems" -> (Append[#, "Statement" -> statementText[#["Name"], env]]& /@ $storeTheorems[storeName[env]])
    |>
];

(* What the theorems of a store say of the functions PureMathBridge/targets.csv has: as in a native layer's index, but the types
   are of TypeTheory's reading of the function, whose arguments can be of a Subtype, which is a condition on them. "Limits" is the
   table's words for where the theorems hold, and "Conventions" what the ledger says of the two definitions, empty where it says
   nothing: Import gives Missing for an empty cell. *)
readTable[name_] := With[{rows = Import[FileNameJoin[{DirectoryName[$bridgeChecks], "PureMathBridge", name}]]}, AssociationThread[First[rows], Replace[#, _Missing -> "", {1}]]& /@ Rest[rows]];
readCorrespondences[env_] := Block[{ledger = readTable["ledger.csv"], theorems = Association[(#["Name"] -> #)& /@ $storeTheorems[storeName[env]]]},
    Map[Function[row, Block[{all = StringSplit[row["theorems"]], names, head, domain, signature},
        names = Select[all, KeyExistsQ[theorems, #]&];
        If[names === {}, Return[Nothing, Block]];
        head = ToExpression[row["wl_symbol"], InputForm, HoldComplete];
        domain = arguments[ToExpression[Replace[head, HoldComplete[f_] :> typeText[f, env]], InputForm, HoldComplete]];
        signature = If[MatchQ[domain, {__HoldComplete}], signatureOf[env, head, domain]];
        If[! AssociationQ[signature], saveFailed["no signature: ", row["wl_symbol"]]];
        If[! AllTrue[names, MemberQ[mentionedNames[env, {HoldComplete[#]}, "Type"], signature["Declaration"]]&], saveFailed["theorems not about ", row["wl_symbol"], ": ", names]];
        <|
            "Head" -> row["wl_symbol"],
            "Domain" -> heldText /@ domain,
            "Type" -> signature["Type"],
            "Declaration" -> signature["Declaration"],
            "Counterpart" -> row["mathlib_declaration"],
            "Status" -> "proved",
            "Coverage" -> If[names === all, "all", "partial"],
            "NotHere" -> Complement[all, names],
            "Conventions" -> SelectFirst[ledger, #["wl_symbol"] === row["wl_symbol"] && #["wl_type"] === row["wl_type"]&]["conventions"],
            "Theorems" -> (<|theorems[#], "Statement" -> statementText[#, env], "Limits" -> row["wl_domain"]|>& /@ names)
        |>
    ]], readTable["targets.csv"]]
];

(* what a store adds to the shared base: its new constants' declarations, which must make the same store over the base again *)
saveAdded[path_, env_] := Block[{file = path <> ".wxf", again},
    If[Export[file, BinarySerialize[addedDeclarations[env, $sharedBase], PerformanceGoal -> "Size"], "Binary"] =!= file, saveFailed[file]];
    again = TypeTheoryEnvironment[$sharedBase, BinaryDeserialize[ReadByteArray[file]]];
    If[! storeQ[again] || addedHash[again, $sharedBase] =!= addedHash[env, $sharedBase], saveFailed["the declarations make another store: ", file]];
    Print["saved  ", FileNameTake[path], "  ", Length[env] - Length[$sharedBase], " constants added, ", FileByteCount[file], " bytes, ", Length[$storeTheorems[storeName[env]]], " theorems"];
    <|
        "Files" -> {<|"File" -> FileNameTake[file], "SHA256" -> fileSHA256[file]|>},
        "Constants" -> Length[env],
        "Added" -> addedNames[env, $sharedBase],
        "AddedHash" -> addedHash[env, $sharedBase],
        If[$native =!= <||>, "Correspondences" -> readCorrespondences[env], Nothing],
        If[$native =!= <||>, "Reused" -> Sort[Intersection[mentionedNames[env, addedConstants[env, $sharedBase]], $native["Names"]]], Nothing],
        "Theorems" -> (Append[#, "Statement" -> statementText[#["Name"], env]]& /@ $storeTheorems[storeName[env]])
    |>
];
