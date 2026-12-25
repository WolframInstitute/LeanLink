(* BRIDGE_SAVE=PATH wolframscript -f NativeLayer.wls BASE-index.json : the theorems about TypeTheory's own functions, proved once
   over a shared base, for scripts about other functions to use. PATH-index.json, which the scripts take in place of the base's,
   has what SharedBase and the scripts' have, and
     "Sources"          the files the theorems are from, their SHA-256 and the names each gives;
     "Correspondences"  for each row of NumberTheory/ledger.csv whose theorems are here: the function, the types of its arguments
                        and of its value, as TypeTheory's elaborator gives them, the kernel's declaration for it at these types,
                        the counterpart in Mathlib, and the theorems with their statements and axioms, the same as in "Stores".
                        A theorem's "Limits" says for which arguments it holds, and is empty where it is all. "Coverage" is
                        partial where the row names more theorems, "NotHere", than this layer has;
     "Missing"          the rows whose theorems are not here. Nothing is claimed for them.
   BRIDGE_EXTRA is the slice of the Lean facts these need and the base has not. RamanujanTau's theorems
   are proved where the facts of Tau.lean are there, and its rows are "Missing" where not. NATIVE_FILES, names of files with
   commas between them, asks for these alone: with FILE:NAME+NAME for a few theorems of one. *)
Get[FileNameJoin[{DirectoryName[$InputFileName], "BridgeChecks.wl"}]];
store = importStore[Last[$ScriptCommandLine]];
If[$native =!= <||>, Print["FAILED there is a native layer under this one"]; Exit[3]];
Get[FileNameJoin[{DirectoryName[$bridgeChecks], "NumberTheory", "Files.wl"}]];
Replace[Environment["NATIVE_FILES"], {
    files_String :> Scan[Replace[StringSplit[#, ":"], {{file_} :> native[file], {file_, names_} :> native[file, StringSplit[names, "+"]]}]&, StringSplit[files, ","]],
    _ :> Scan[native, Join[$nativeFiles, Keys[Select[$modularFiles, KeyExistsQ[store, #]&]]]]
}];

(* the ledger's types: N, Z, Q and Prop, and TypeTheory's own notation *)
ledgerType[text_] := StringReplace[text, WordBoundary ~~ t : "N" | "Z" | "Q" | "Prop" ~~ WordBoundary :> Replace[t, {"N" -> "NonNegativeIntegers", "Z" -> "Integers", "Q" -> "Rationals", _ -> "TypeUniverse[0]"}]];

theorems = Association[(#["Name"] -> #)& /@ $storeTheorems[storeName[store]]];
(* the ledger's last column: a theorem, or a theorem, a comma and its limits, and a semicolon between several *)
correspondence[{function_, type_, counterpart_, theorem_}] := Block[{limits = StringSplit[theorem, "; "], names, head, domain, signature},
    limits = Association[Replace[StringSplit[#, ", ", 2], {{name_} :> name -> "", {name_, limit_} :> name -> limit}]& /@ limits];
    If[theorem === "" || ! AllTrue[Keys[limits], StringMatchQ[LetterCharacter ~~ WordCharacter ...]], problem[function, {"theorems not as expected", theorem}]; Return[Nothing, Block]];
    names = Select[Keys[limits], KeyExistsQ[theorems, #]&];
    If[names === {}, Return[Missing[<|"Function" -> function, "Type" -> type, "Theorem" -> theorem|>], Block]];
    head = ToExpression[First[StringSplit[function, " "]], InputForm, HoldComplete];
    domain = arguments[ToExpression["TypeSpecifier[" <> ledgerType[type] <> "]", InputForm, HoldComplete] /. HoldComplete[TypeSpecifier[t_]] :> HoldComplete[t]];
    signature = signatureOf[store, head, domain];
    If[! AssociationQ[signature] || StringDelete[signature["Type"], " "] =!= StringDelete[ledgerType[type], " "], problem[function, {"another type", type, signature}]; Return[Nothing, Block]];
    Scan[If[! MemberQ[mentionedNames[store, {HoldComplete[#]}, "Type"], signature["Declaration"]], problem[#, {"it is not about", signature["Declaration"]}]]&, names];
    Scan[If[limits[#] === "" && conditionalQ[ToExpression[typeText[#, store], InputForm, HoldComplete]], problem[#, {"its statement has a condition the ledger does not have", typeText[#, store]}]]&, names];
    <|
        "Head" -> constantName[head],
        "Domain" -> heldText /@ domain,
        "Type" -> signature["Type"],
        "Declaration" -> signature["Declaration"],
        "Counterpart" -> counterpart,
        "Status" -> "proved",
        "Coverage" -> If[Length[names] === Length[limits], "all", "partial"],
        "NotHere" -> Complement[Keys[limits], names],
        "Theorems" -> (<|theorems[#], "Statement" -> typeText[#, store], "Limits" -> limits[#]|>& /@ names)
    |>
];
rows = correspondence /@ Rest[Import[FileNameJoin[{DirectoryName[$bridgeChecks], "NumberTheory", "ledger.csv"}]]];
found = Select[rows, AssociationQ];
If[! DuplicateFreeQ[{#["Head"], #["Domain"]}& /@ found], problem["ledger.csv", "two rows for one signature"]];
$indexFields = <|
    "Layer" -> "native",
    "Sources" -> Values[$sources],
    "Correspondences" -> found,
    "Missing" -> Cases[rows, Missing[row_] :> row]
|>;
Print["correspondences: ", Length[found], " signatures of ", CountDistinct[#["Head"]& /@ found], " functions; ", Length[rows] - Length[found], " rows of the ledger not here"];
finish[]
