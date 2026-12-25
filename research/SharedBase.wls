(* BRIDGE_SAVE=PATH wolframscript -f SharedBase.wls slice.wxf : the declarations of a slice alone, checked over TypeTheory's
   "NumberTheory" and saved. The bridge scripts take PATH-index.json in place of a slice. *)
Get[FileNameJoin[{DirectoryName[$InputFileName], "BridgeChecks.wl"}]];
$saveTTE = False;
store = importStore[Last[$ScriptCommandLine]];
finish[]
