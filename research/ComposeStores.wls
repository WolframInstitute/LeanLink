(* BRIDGE_EXTRA=EXTRA.wxf BRIDGE_SAVE=PATH wolframscript -f ComposeStores.wls SCRIPT-index.json ... native-index.json : one store
   with what all of these scripts, saved over the same native layer, add to it, for statements about functions of several of
   them. EXTRA.wxf is the slice of the Lean facts any of them needs besides. Nothing is proved again, but the kernel checks every
   declaration again. In the order of the command line, each store becomes a package of what the ones before it do not have:
   - a constant with the same record as the one there, or a theorem with the same statement, is not repeated;
   - a function read with another number of arguments than the one there cannot be in the same store. It goes, with what
     depends on it, to an alternative, which has all it needs besides the native layer and the slice and goes over these alone.
     Of a script's own stores the one with more arguments comes first;
   - any other constant of the same name is a conflict, and nothing is saved.
   With MIXED, a file with prove and refuse, its theorems over all the packages are the last package, "Mixed".
   PATH-index.json has "Layer" -> "composed", the native layer's file and the extra slice's, and
     "Packages"      in the order to load them: "ID", the file, "From" the script's index and its store, "Added", "Repeated" the
                     names left out and the package that has each, "DependsOn" the packages to load before it, in order, each
                     with the SHA-256 of its file, "Reused" of the native layer, "Theorems" and "Correspondences";
     "Alternatives"  the same, with "InPlaceOf": each function and the package with its other reading;
     "Signatures"    the numbers of different typed signatures, and of entries for them in the scripts' stores;
     "NativeMissing" the rows the native layer has no theorem for.
   RecheckStores.wls checks all this again in a new kernel. *)
Get[FileNameJoin[{DirectoryName[$InputFileName], "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
paths = Select[Rest[$ScriptCommandLine], StringEndsQ["-index.json"]];
store = importStore[Last[paths]];
If[$native === <||>, Print["FAILED no native layer: ", Last[paths]]; Exit[3]];

(* the constants a store adds, in order, by their names' text, each with its declaration *)
readAdded[path_, index_, entry_] := Block[{file = FileNameJoin[{DirectoryName[path], entry["Files"][[1, "File"]]}], declarations, r},
    If[fileSHA256[file] =!= entry["Files"][[1, "SHA256"]], refuseIndex[path, "another file: " <> file]];
    declarations = BinaryDeserialize[ReadByteArray[file]];
    r = TypeTheoryEnvironment[$sharedBase, declarations];
    If[! storeQ[r] || addedHash[r, $sharedBase] =!= entry["AddedHash"], refuseIndex[path, r]];
    If[Length[declarations] =!= Length[entry["Added"]] || addedNames[r, $sharedBase] =!= entry["Added"], refuseIndex[path, "a declaration with several constants"]];
    <|"Store" -> r, "Constants" -> AssociationThread[entry["Added"], addedConstants[r, $sharedBase]], "Declarations" -> AssociationThread[entry["Added"], declarations]|>
];
readScript[path_] := Block[{index = Import[path, "RawJSON"], id = StringDelete[FileNameTake[path], "-index.json"]},
    If[index["SharedBase", "SHA256"] =!= fileSHA256[Last[paths]], refuseIndex[path, "it is over another native layer"]];
    SortBy[
        MapIndexed[<|"ID" -> id <> "-" <> ToString[First[#2]], "From" -> <|"File" -> FileNameTake[path], "SHA256" -> fileSHA256[path], "Store" -> First[#2]|>, "Path" -> path, "Index" -> index, "Entry" -> #1|>&, index["Stores"]],
        -Total[Length[#["Domain"]]& /@ #["Entry", "Correspondences"]]&
    ]
];

theoremQ[env_, name_] := WolframInstitute`TypeTheory`PackageScope`constantRecord[env, name]["Kind"] === "Theorem";
sameConstant[one_, other_, name_] := recordHash[one, name] === recordHash[other, name] ||
    theoremQ[one, name] && theoremQ[other, name] && recordHash[one, name, "UniverseParameters", "Type"] === recordHash[other, name, "UniverseParameters", "Type"];
functionQ[HoldComplete[_String]] := False;
functionQ[_] := True;

(* the names store has, as its records are kept: KeyExistsQ of a store does not take these *)
$here = AssociationThread[WolframInstitute`TypeTheory`PackageScope`environmentNames[store], True];
$provider = <||>; $files = <||>; $contents = <||>; packages = {}; alternatives = {};
(* the packages before that these names need, with those they need, in order *)
dependencies[mentioned_] := With[{direct = DeleteDuplicates[Lookup[$provider, Select[mentioned, KeyExistsQ[$provider, #]&]]]},
    With[{all = Union[direct, Join @@ (Function[id, #["ID"]& /@ SelectFirst[packages, #["ID"] === id&]["DependsOn"]] /@ direct)]}, <|"ID" -> #, "SHA256" -> $files[#]|>& /@ Select[Keys[$files], MemberQ[all, #]&]]
];
package[id_, from_, source_, names_, under_, entry_, fields_] := Block[{file = Environment["BRIDGE_SAVE"] <> "-" <> id <> ".wxf", env, mentioned, own, bytes},
    If[FileExistsQ[file], saveFailed["there is a file of this name: ", file]];
    env = TypeTheoryEnvironment[under, Values[source["Declarations"][[Key /@ names]]]];
    If[! storeQ[env] || addedNames[env, under] =!= names, saveFailed["the declarations make another store: ", id, " ", env]];
    bytes = $contents[file] = BinarySerialize[Values[source["Declarations"][[Key /@ names]]], PerformanceGoal -> "Size"];
    mentioned = Complement[mentionedNames[env, addedConstants[env, under]], names];
    own = Select[entry["Correspondences"], SubsetQ[names, Lookup[#["Theorems"], "Name"]]&];
    {env, <|
        "ID" -> id,
        "Files" -> {<|"File" -> FileNameTake[file], "SHA256" -> Hash[bytes, "SHA256", "HexString"]|>},
        "From" -> from,
        "Added" -> names,
        "AddedHash" -> addedHash[env, under],
        fields[mentioned],
        "Reused" -> Sort[Intersection[mentioned, $native["Names"]]],
        "Correspondences" -> own,
        "Theorems" -> Select[entry["Theorems"], MemberQ[names, #["Name"]]&]
    |>}
];

compose[script_] := Block[{source = readAdded[script["Path"], script["Index"], script["Entry"]], entry = script["Entry"], new = {}, repeated = {}, apart = {}, instead = {}, uses, closure, env, record},
    uses = Association[Function[name, name -> DeleteCases[Intersection[mentionedNames[source["Store"], {source["Constants"][name]}], entry["Added"]], name]] /@ entry["Added"]];
    Scan[
        Function[name, With[{constant = source["Constants"][name]}, Which[
            IntersectingQ[uses[name], apart], AppendTo[apart, name],
            ! KeyExistsQ[$here, constant], AppendTo[new, name],
            sameConstant[source["Store"], store, constant], AppendTo[repeated, name],
            functionQ[constant], AppendTo[apart, name]; AppendTo[instead, name],
            True, problem[name, {"CONFLICT", script["ID"], Lookup[$provider, name, "the base"]}]
        ]]],
        entry["Added"]
    ];
    If[ new =!= {},
        {env, record} = package[script["ID"], script["From"], source, new, store, entry, <|"Repeated" -> AssociationMap[$provider, repeated], "DependsOn" -> dependencies[#]|>&];
        AssociateTo[$here, AssociationThread[addedConstants[env, store], True]];
        store = env; AppendTo[packages, record];
        $files[script["ID"]] = record["Files"][[1, "SHA256"]];
        AssociateTo[$provider, AssociationMap[script["ID"]&, new]]
    ];
    If[ apart =!= {},
        closure = FixedPoint[Union[#, Join @@ Lookup[uses, #]]&, apart];
        AppendTo[alternatives, Last[package[script["ID"] <> "-alternative", script["From"], source, Select[entry["Added"], MemberQ[closure, #]&], $sharedBase, entry,
            <|"InPlaceOf" -> AssociationMap[$provider, instead], "DependsOn" -> {}|>&]]]
    ];
    Print["composed ", script["ID"], "  ", Length[new], " new, ", Length[repeated], " there already, ", Length[apart], " apart ", instead]
];
scripts = Join @@ (readScript /@ Most[paths]);
(* two scripts with different theorems of one name are seen from the indexes, before the kernel checks anything again *)
KeyValueMap[
    Function[{name, found}, If[! SameQ @@ found[[All, 2]] && ! SameQ @@ found[[All, 1]], problem[name, {"DIFFERENT STATEMENTS", Union[found[[All, 1]]]}]]],
    GroupBy[Join @@ (Function[script, {script["From", "File"], #["Statement"], #["Name"]}& /@ script["Entry", "Theorems"]] /@ scripts), Last]
];
If[$bad > 0, Print["NOTHING SAVED"]; Exit[1]];
Scan[compose, scripts];

If[StringQ[Environment["MIXED"]] && $bad === 0,
    under = store; $storeTheorems[storeName[store]] = {};
    Get[Environment["MIXED"]];
    With[{names = addedNames[store, under], record = Last[package["Mixed", <|"File" -> FileNameTake[Environment["MIXED"]], "SHA256" -> fileSHA256[Environment["MIXED"]]|>,
            <|"Declarations" -> AssociationThread[addedNames[store, under], addedDeclarations[store, under]]|>, addedNames[store, under], under,
            <|"Correspondences" -> {}, "Theorems" -> (Append[#, "Statement" -> statementText[#["Name"], store]]& /@ $storeTheorems[storeName[store]])|>,
            <|"Repeated" -> <||>, "DependsOn" -> dependencies[#]|>&]]},
        If[names === {}, problem["Mixed", "there is no mixed statement"]]; AppendTo[packages, record]
    ]
];

signatures[entries_] := {#["Head"], #["Domain"]}& /@ Join @@ Lookup[entries, "Correspondences"];
all = DeleteDuplicates[signatures[Lookup[scripts, "Entry"]]];
If[Union[signatures[packages], signatures[alternatives]] =!= Union[all], problem["signatures", {"lost", Complement[all, signatures[packages], signatures[alternatives]]}]];
Print[If[$bad > 0, ToString[$bad] <> " PROBLEMS", "ALL AS EXPECTED"]]; If[$bad > 0, Print["NOTHING SAVED"]; Exit[1]];
KeyValueMap[If[Export[#1, #2, "Binary"] =!= #1 || fileSHA256[#1] =!= Hash[#2, "SHA256", "HexString"], saveFailed[#1]]&, $contents];
saveIndex[Environment["BRIDGE_SAVE"] <> "-index.json", <|
    "SharedBase" -> <|"File" -> FileNameTake[Last[paths]], "SHA256" -> fileSHA256[Last[paths]]|>,
    If[StringQ[Environment["BRIDGE_EXTRA"]], "Extra" -> <|"File" -> FileNameTake[Environment["BRIDGE_EXTRA"]], "SHA256" -> fileSHA256[Environment["BRIDGE_EXTRA"]]|>, Nothing],
    $versions,
    "Layer" -> "composed",
    "Constants" -> Length[store],
    "AddedHash" -> addedHash[store, $sharedBase],
    "Signatures" -> <|
        "Different" -> Length[all],
        "InPackages" -> Length[Union[signatures[packages]]],
        "OnlyInAlternatives" -> Length[Complement[signatures[alternatives], signatures[packages]]],
        "EntriesInScripts" -> Length[signatures[Lookup[scripts, "Entry"]]],
        "Functions" -> CountDistinct[First /@ all],
        "Partial" -> Count[Join @@ Lookup[Join[packages, alternatives], "Correspondences"], c_ /; c["Coverage"] =!= "all"],
        "Native" -> Length[$native["Correspondences"]]
    |>,
    "NativeMissing" -> $native["Missing"],
    "Packages" -> packages,
    "Alternatives" -> alternatives
|>];
Print["saved ", Length[packages], " packages, ", Length[store], " constants, ", Length[alternatives], " alternatives; ", Length[all], " signatures, ", Length[Union[signatures[packages]]], " of them in the packages"]
