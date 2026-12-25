(* wolframscript -f SharedTTE.wls PATH-index.json : PATH-1.tte beside the PATH-1.wxf SharedBase.wls saved. It must open with
   the names of the .wxf's constants, in order, and with the index's hash of all the records, as its header gives it: TypeTheory
   0.99.0 checks only the file's directory when it opens a .tte. So nothing here reads the records again from the .tte. Doing it,
   with contentHashOf, did not end in 9 minutes for a file of 6,527 constants. The index stays as it is, since the scripts' indexes name it by its SHA-256.
   TYPETHEORY_DIR names TypeTheory's folder. *)
PacletDirectoryLoad[Environment["TYPETHEORY_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`TypeTheory`"]];
stop[what__] := (Print["FAILED ", what]; Exit[1]);
hash[env_] := Information[env, "Provenance"]["Hash"];
path = Last[$ScriptCommandLine]; entry = First[Import[path, "RawJSON"]["Stores"]];
wxf = FileNameJoin[{DirectoryName[path], entry["Files"][[1, "File"]]}]; tte = StringReplace[wxf, ".wxf" ~~ EndOfString -> ".tte"];
If[FileExistsQ[tte], stop["there is a file: ", tte]];
If[FileHash[wxf, "SHA256", All, "HexString"] =!= entry["Files"][[1, "SHA256"]], stop["another file: ", wxf]];
env = TypeTheoryEnvironment[File[wxf]];
If[Head[env] =!= TypeTheoryEnvironment || hash[env] =!= entry["Hash"], stop["other constants: ", wxf]];
{t, written} = AbsoluteTiming[Export[tte, env, "TTE"]];
If[written =!= tte, stop[tte, ": ", written]];
{r, again} = AbsoluteTiming[TypeTheoryEnvironment[File[tte]]];
If[Head[again] =!= TypeTheoryEnvironment || Keys[again] =!= Keys[env] || hash[again] =!= entry["Hash"], stop["other constants: ", tte]];
Print["saved  ", FileNameTake[tte], "  ", Length[env], " constants, ", FileByteCount[tte], " bytes, written in ", Round[t, 0.1], " s, opened in ", Round[r, 0.1], " s, records not read back, SHA-256 ", FileHash[tte, "SHA256", All, "HexString"]]
