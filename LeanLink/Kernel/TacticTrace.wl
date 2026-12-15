(* ::Package:: *)

BeginPackage["Wolfram`LeanLink`"];

LeanTacticTrace::usage = "LeanTacticTrace[File[source], module, File[output]] elaborates a Lean module and writes its tactic trace to a new UTF-8 NDJSON file."

Begin["`Private`"];

Options[LeanTacticTrace] = {"ProjectDir" -> Automatic, "ModuleSetup" -> None}

$traceModuleFn := With[{function = Quiet[LibraryFunctionLoad[$ShimLib, "leanlink_wl_trace_module", ConstantArray["UTF8String", 5], {Integer, 1}]]},
    If[MatchQ[function, _LibraryFunction], $traceModuleFn = function, $Failed]
]

LeanTacticTrace[File[source_String], module_String, File[output_String], OptionsPattern[]] := Block[{input = ExpandFileName[source], destination = ExpandFileName[output], project, setup, toolchain, searchPath, staging, result},
    If[FileType[input] =!= File || ! StringEndsQ[input, ".lean"] || StringTrim[module] === "", Return[evaluationFailure["LeanTacticTraceInput", "Give a Lean source file and its module name."], Block]];
    If[FileExistsQ[destination] || ! DirectoryQ[DirectoryName[destination]], Return[evaluationFailure["LeanTacticTraceOutput", "The output path must be new and its parent directory must exist."], Block]];
    project = Replace[OptionValue["ProjectDir"], Automatic :> leanFileRoot[input]];
    If[! StringQ[project] || ! DirectoryQ[project], Return[evaluationFailure["InvalidOption", "ProjectDir must be a directory."], Block]];
    setup = Replace[OptionValue["ModuleSetup"], {None -> "", File[path_String] :> ExpandFileName[path], _ -> $Failed}];
    If[! StringQ[setup] || setup =!= "" && FileType[setup] =!= File, Return[evaluationFailure["InvalidOption", "ModuleSetup must be None or a Lean module setup file."], Block]];
    toolchain = leanToolchainDir[];
    If[ ! StringQ[toolchain] || ! MatchQ[$traceModuleFn, _LibraryFunction],
        Return[evaluationFailure["LeanTacticTraceUnavailable", "The pinned Lean toolchain and a LeanLink shim with tactic trace support are required."], Block]
    ];
    searchPath = StringRiffle[DeleteDuplicates[Append[StringSplit[resolveSearchPath[ExpandFileName[project]], $searchPathSeparator], FileNameJoin[{toolchain, "lib", "lean"}]]], $searchPathSeparator];
    staging = FileNameJoin[{DirectoryName[destination], ".leanlink-trace-" <> CreateUUID[]}];
    WithCleanup[
        result = Quiet[decodeWXF[$traceModuleFn[input, module, searchPath, staging, setup]]];
        Which[
            ! AssociationQ[result] || ! TrueQ[result["ok"]],
                evaluationFailure["LeanTacticTraceFailed", "Lean could not elaborate the module and write its tactic trace.", <|"Diagnostics" -> If[AssociationQ[result], result["error"], result]|>]
            ,
            StringQ[Quiet[RenameFile[staging, destination]]],
                File[destination]
            ,
            True,
                evaluationFailure["LeanTacticTraceOutput", "Could not move the completed trace to the requested path."]
        ]
        ,
        If[FileExistsQ[staging], DeleteFile[staging]]
    ]
]

End[];

EndPackage[];
