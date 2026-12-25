(* wolframscript -f RecheckStores.wls PATH-index.json ... : the stores BridgeChecks.wl saved, checked again in this kernel, which
   made none of them: every file is the one the index names, every declaration of the .wxf passes TypeTheory's kernel again,
   and the theorems have the index's statements and axioms. The .tte must have the same names and, in its header, the same hash of
   all its records; of the records only the theorems' statements are read from it. A store saved as what it adds to a shared base needs the base's files in the same folder:
   the base is checked again, once for all the indexes, and the declarations over it. TYPETHEORY_DIR names TypeTheory's folder; PureMath need not be loaded. *)
PacletDirectoryLoad[Environment["TYPETHEORY_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`TypeTheory`"]];
Get[FileNameJoin[{DirectoryName[$InputFileName], "AddedStores.wl"}]];
(* LeanLink is needed only to import a slice again *)
If[StringQ[Environment["LEANLINK_DIR"]], PacletDirectoryLoad[Environment["LEANLINK_DIR"]]; Needs["Wolfram`LeanLink`"]; Get[Wolfram`LeanLink`Private`$typeTheoryTranslationFile]];
stop[what__] := (Print["FAILED ", what]; Exit[1]);
(* contexts are left out: the index was written with PureMath's symbols visible *)
bare[text_] := StringDelete[text, RegularExpression["([A-Za-z$][A-Za-z0-9$]*`)+"]];

(* TypeTheoryTerm holds its first argument, so the name comes in as a pattern's value *)
recheckTheorem[name_String, theorem_, stores : {env_, ___}] := With[{closure = TypeTheoryAxiomClosure[TypeTheoryTerm[name, env]]},
    If[! AssociationQ[closure] || Sort[Keys[closure]] =!= Sort[theorem["Axioms"]], stop[name, " has other axioms: ", closure]];
    If[Or @@ (bare[typeText[name, #]] =!= bare[theorem["Statement"]]& /@ stores), stop[name, " has another statement"]]
];

checkedEntry[entry_, folder_] := Block[{files = FileNameJoin[{folder, #["File"]}]& /@ entry["Files"], env},
    sameFiles[files, entry];
    env = TypeTheoryEnvironment[File[First[files]], "Check" -> True];
    If[Head[env] =!= TypeTheoryEnvironment || ! TrueQ[Information[env, "Provenance"]["Checked"]], stop[First[files], ": ", env]];
    env
];
sameFiles[files_, entry_] := MapThread[If[FileHash[#1, "SHA256", All, "HexString"] =!= #2["SHA256"], stop["another file: ", #1]]&, {files, entry["Files"]}];
sameStore[env_, entry_, what_] := With[{hash = WolframInstitute`TypeTheory`PackageScope`environmentContentHash[env]},
    If[! StringQ[hash] || {Length[env], hash} =!= {entry["Constants"], entry["Hash"]}, stop["other constants: ", what]]
];

(* Checking a large file rebuilds every record and takes hours. With BASE_SLICE, the slice the base was made from, the slice is
   imported again in this kernel instead, each declaration checked by TypeTheory's, and the file must have the same hash of all
   its records as the store that makes. *)
fromSlice[path_, entry_, folder_] := Block[{slice = Environment["BASE_SLICE"], files = FileNameJoin[{folder, #["File"]}]& /@ entry["Files"], env},
    sameFiles[files, entry];
    If[FileHash[slice, "SHA256", All, "HexString"] =!= Import[path, "RawJSON"]["Slice"]["SHA256"], stop["the base was made from another slice"]];
    env = Wolfram`LeanLink`Private`importExportSlice[BinaryDeserialize[ReadByteArray[slice]], TypeTheoryEnvironment["NumberTheory"], Wolfram`LeanLink`Private`$libraryLeanNames];
    If[Head[env] =!= TypeTheoryEnvironment, stop[slice, ": ", env]];
    Scan[If[Information[TypeTheoryEnvironment[File[#]], "Provenance"]["Hash"] =!= entry["Hash"], stop["other constants: ", #]]&, files];
    env
];

(* the shared bases checked already, by the SHA-256 of their index *)
$bases = <||>;
sharedBase[shared_, folder_] := With[{path = FileNameJoin[{folder, shared["File"]}]},
    If[FileHash[path, "SHA256", All, "HexString"] =!= shared["SHA256"], stop["another file: ", path]];
    Lookup[$bases, shared["SHA256"], $bases[shared["SHA256"]] = With[{index = Import[path, "RawJSON"]}, With[{entry = First[index["Stores"]]},
        With[{env = Which[
            KeyExistsQ[index, "SharedBase"], First[added[index, folder, entry]],
            StringQ[Environment["BASE_SLICE"]], fromSlice[path, entry, folder],
            True, checkedEntry[entry, folder]
        ]},
            If[! KeyExistsQ[index, "SharedBase"], sameStore[env, entry, path]];
            Print["checked again  ", FileNameTake[path], "  ", Length[env], " constants"]; env
        ]
    ]]]
];

(* {the store, the base} of an entry saved as what it adds to a base, which can itself be saved so, as the native layer is *)
added[index_, folder_, entry_] := Block[{file = FileNameJoin[{folder, entry["Files"][[1, "File"]]}], base = extended[index, folder, sharedBase[index["SharedBase"], folder]], env},
    sameFiles[{file}, entry];
    env = TypeTheoryEnvironment[base, BinaryDeserialize[ReadByteArray[file]]];
    If[Head[env] =!= TypeTheoryEnvironment, stop[file, ": ", env]];
    If[{Length[env], addedHash[env, base]} =!= {entry["Constants"], entry["AddedHash"]}, stop["other constants: ", file]];
    {env, base}
];

(* what the index says a script reuses of the native layer under it: the script's own constants mention just these *)
recheckReuse[index_, folder_, entry_, {env_, base_}] := If[entry["Added"] =!= addedNames[env, base] && KeyExistsQ[index, "BaseHash"], stop["it adds other names"], With[{layer = Import[FileNameJoin[{folder, index["SharedBase", "File"]}], "RawJSON"]},
    If[ layer["Layer"] === "native",
        With[{names = Join @@ Lookup[layer["Sources"], "Names"]},
            If[Sort[Intersection[mentionedNames[env, addedConstants[env, base]], names]] =!= entry["Reused"], stop["it reuses other theorems: ", index["SharedBase", "File"]]];
            If[IntersectingQ[addedNames[env, base], names], stop["it has names of the native layer again"]]
        ]
    ]
]];

(* the correspondences of a native layer or of a script: the kernel gives the function the index's type, and there are theorems, each about that
   function and with the statement and axioms it has among the entry's, which are checked themselves *)
recheckCorrespondence[c_, env_, entry_] := With[{s = signatureOf[env, ToExpression[c["Head"], InputForm, HoldComplete], ToExpression[#, InputForm, HoldComplete]& /@ c["Domain"]]},
    If[! AssociationQ[s] || {bare[s["Type"]], s["Declaration"]} =!= {bare[c["Type"]], c["Declaration"]}, stop["another signature: ", c["Head"], " ", c["Domain"]]];
    If[! MatchQ[c["Theorems"], {__Association}] || ! SubsetQ[entry["Theorems"], KeyDrop["Limits"] /@ c["Theorems"]], stop["other theorems than the layer's: ", c["Head"], " ", c["Domain"]]];
    If[! AllTrue[c["Theorems"], StringQ[#["Limits"]]&] || c["Coverage"] =!= If[c["NotHere"] === {}, "all", "partial"], stop["no word of what the theorems cover: ", c["Head"], " ", c["Domain"]]];
    If[IntersectingQ[c["NotHere"], Lookup[entry["Theorems"], "Name"]], stop["theorems said not to be here: ", c["NotHere"]]];
    Scan[If[! MemberQ[mentionedNames[env, {HoldComplete[#]}, "Type"], c["Declaration"]], stop[#, " is not about ", c["Declaration"]]]&, Lookup[c["Theorems"], "Name"]]
];
(* and what the layer adds is what its sources are said to give, each name once *)
recheckLayer[index_, env_, base_, entry_] := (
    If[Sort[Join @@ Lookup[index["Sources"], "Names"]] =!= Sort[addedNames[env, base]], stop["the sources give other names"]];
    If[! DuplicateFreeQ[{#["Head"], #["Domain"]}& /@ index["Correspondences"]], stop["two entries for one signature"]];
    Scan[recheckCorrespondence[#, env, entry]&, index["Correspondences"]]
);

(* with the extra slice beside the index, where it names one *)
extended[index_, folder_, base_] := If[ ! KeyExistsQ[index, "Extra"], base,
    With[{path = FileNameJoin[{folder, index["Extra", "File"]}]},
        If[FileHash[path, "SHA256", All, "HexString"] =!= index["Extra", "SHA256"], stop["another file: ", path]];
        importExtra[base, path]
    ]
];

recheck[index_, folder_][entry_] := Block[{file = FileNameJoin[{folder, entry["Files"][[1, "File"]]}], base, t, env, stores},
    {t, env} = AbsoluteTiming[If[KeyExistsQ[index, "SharedBase"], {env, base} = added[index, folder, entry]; env, checkedEntry[entry, folder]]];
    If[KeyExistsQ[index, "SharedBase"], recheckReuse[index, folder, entry, {env, base}], sameStore[env, entry, file]];
    If[index["Layer"] === "native", recheckLayer[index, env, base, entry]];
    Scan[recheckCorrespondence[#, env, entry]&, Lookup[entry, "Correspondences", {}]];
    stores = {env};
    If[ ! KeyExistsQ[index, "SharedBase"],
        AppendTo[stores, TypeTheoryEnvironment[File[FileNameJoin[{folder, entry["Files"][[2, "File"]]}]]]];
        If[ Head[Last[stores]] =!= TypeTheoryEnvironment || Keys[Last[stores]] =!= Keys[env] || Information[Last[stores], "Provenance"]["Hash"] =!= entry["Hash"],
            stop["other constants: ", entry["Files"][[2, "File"]]]
        ]
    ];
    Scan[recheckTheorem[#["Name"], #, stores]&, entry["Theorems"]];
    Print["checked again  ", FileNameTake[file], "  ", Length[env], " constants, ", Length[entry["Theorems"]], " theorems, ", Round[t, 0.1], " s"]
];

(* The packages ComposeStores.wls made, all in one store, each over those before it, and each alternative over the native layer
   alone. A package may use only the ones it says it depends on, so loading these before it is enough. *)
recheckComposed[index_, folder_] := Block[{base = extended[index, folder, sharedBase[index["SharedBase"], folder]], packages = index["Packages"], ids, digests, provider = <||>, layer, native, part, env, entries},
    layer = Import[FileNameJoin[{folder, index["SharedBase", "File"]}], "RawJSON"]; native = Join @@ Lookup[layer["Sources"], "Names"];
    ids = Lookup[packages, "ID"]; digests = AssociationThread[ids, #["Files"][[1, "SHA256"]]& /@ packages];
    part[p_, under_, before_] := Block[{file = FileNameJoin[{folder, p["Files"][[1, "File"]]}], new, mentioned, needs = Lookup[p["DependsOn"], "ID", {}]},
        sameFiles[{file}, p];
        new = TypeTheoryEnvironment[under, BinaryDeserialize[ReadByteArray[file]]];
        If[Head[new] =!= TypeTheoryEnvironment, stop[file, ": ", new]];
        If[addedNames[new, under] =!= p["Added"] || addedHash[new, under] =!= p["AddedHash"], stop["other constants: ", file]];
        mentioned = Complement[mentionedNames[new, addedConstants[new, under]], p["Added"]];
        If[p["Reused"] =!= Sort[Intersection[mentioned, native]], stop[p["ID"], " reuses other native theorems"]];
        If[ needs =!= Select[before, MemberQ[needs, #]&] || p["DependsOn"] =!= (<|"ID" -> #, "SHA256" -> digests[#]|>& /@ needs) || ! SubsetQ[needs, DeleteMissing[Lookup[provider, mentioned]]] ||
                ! AllTrue[needs, SubsetQ[needs, Lookup[SelectFirst[packages, Function[q, q["ID"] === #]]["DependsOn"], "ID", {}]]&],
            stop[p["ID"], " depends on other packages than it says"]
        ];
        Scan[recheckCorrespondence[#, new, p]&, p["Correspondences"]];
        Scan[recheckTheorem[#["Name"], #, {new}]&, p["Theorems"]];
        new
    ];
    env = Fold[
        Function[{under, p}, With[{new = part[p, under, Select[ids, MemberQ[Values[provider], #]&]]},
            If[! AllTrue[Keys[p["Repeated"]], provider[#] === p["Repeated"][#]&], stop[p["ID"], " leaves out what is not there"]];
            AssociateTo[provider, AssociationMap[p["ID"]&, p["Added"]]];
            Print["checked again  ", p["ID"], "  ", Length[p["Added"]], " constants, ", Length[p["Theorems"]], " theorems, after ", Lookup[p["DependsOn"], "ID", {}]]; new
        ]],
        base, packages
    ];
    If[{Length[env], addedHash[env, base]} =!= {index["Constants"], index["AddedHash"]}, stop["the packages make another store"]];
    Scan[Function[p, With[{alone = part[p, base, {}]},
        If[p["InPlaceOf"] === <||> || ! AllTrue[Keys[p["InPlaceOf"]], provider[#] === p["InPlaceOf"][#] && MemberQ[p["Added"], #] && recordHash[alone, heldName[#]] =!= recordHash[env, heldName[#]]&], stop[p["ID"], " is no alternative"]];
        Print["checked again  ", p["ID"], "  over the native layer alone, in place of ", Normal[p["InPlaceOf"]]]
    ]], index["Alternatives"]];
    entries[parts_] := {#["Head"], #["Domain"]}& /@ Join @@ Lookup[parts, "Correspondences", {}];
    With[{main = Union[entries[packages]], other = Union[entries[index["Alternatives"]]]},
        If[ {Length[Union[main, other]], Length[main], Length[Complement[other, main]], CountDistinct[First /@ Union[main, other]], Length[layer["Correspondences"]]} =!= Lookup[index["Signatures"], {"Different", "InPackages", "OnlyInAlternatives", "Functions", "Native"}],
            stop["other numbers of signatures"]
        ]
    ];
    If[index["NativeMissing"] =!= layer["Missing"], stop["the native layer has other rows missing"]];
    Print["checked again  one store of ", Length[packages], " packages  ", Length[env], " constants"]
];
heldName[text_] := With[{symbol = ToExpression[text, InputForm, HoldComplete]}, If[StringContainsQ[text, "`"], symbol, HoldComplete[text]]];

Scan[
    Function[path, With[{index = Import[path, "RawJSON"]},
        If[! AssociationQ[index], stop["no index: ", path]];
        If[PacletObject["WolframInstitute/TypeTheory"]["Version"] =!= index["TypeTheory"], stop["saved with TypeTheory ", index["TypeTheory"]]];
        If[KeyExistsQ[index, "BaseHash"] && index["BaseHash"] =!= WolframInstitute`TypeTheory`PackageScope`environmentContentHash[TypeTheoryEnvironment["NumberTheory"]], stop["saved over another NumberTheory"]];
        If[index["Layer"] === "composed", recheckComposed[index, DirectoryName[path]], Scan[recheck[index, DirectoryName[path]], index["Stores"]]]
    ]],
    Select[$ScriptCommandLine, StringEndsQ["-index.json"]]
];
Print["ALL STORES CHECKED AGAIN"]
