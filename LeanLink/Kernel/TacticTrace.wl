(* ::Package:: *)

BeginPackage["Wolfram`LeanLink`"];

LeanTacticTrace::usage = "LeanTacticTrace[File[source], module, File[output]] elaborates a Lean module and writes its tactic trace to a new UTF-8 NDJSON file.\nLeanTacticTrace[File[source], module, File[output], \"Theorems\" -> names] writes the assignment graphs of the specified tactic proofs.\nLeanTacticTrace[proof] lists recorded TypeTheory actions and any Lean commands stored with the proof.\nLeanTacticTrace[env, name] reads the tactic record of a theorem in a TypeTheory environment without running Lean."

Begin["`Private`"];

Options[LeanTacticTrace] = {"ProjectDir" -> Automatic, "ModuleSetup" -> None, "Theorems" -> None}

$traceModuleFn := With[{function = Quiet[LibraryFunctionLoad[$ShimLib, "leanlink_wl_trace_module", ConstantArray["UTF8String", 5], {Integer, 1}]]},
    If[MatchQ[function, _LibraryFunction], $traceModuleFn = function, $Failed]
]

$proofTraceFn := With[{function = Quiet[LibraryFunctionLoad[$ShimLib, "leanlink_wl_proof_trace", ConstantArray["UTF8String", 6], {Integer, 1}]]},
    If[MatchQ[function, _LibraryFunction], $proofTraceFn = function, $Failed]
]

traceTheoremNameQ[name_String] := StringTrim[name] =!= "" && StringFreeQ[name, "\n" | "\r" | FromCharacterCode[0]]

LeanTacticTrace[File[source_String], module_String, File[output_String], OptionsPattern[]] := Block[{input = ExpandFileName[source], destination = ExpandFileName[output], project, setup, toolchain, searchPath, staging, result, theorems = OptionValue["Theorems"], function},
    If[FileType[input] =!= File || ! StringEndsQ[input, ".lean"] || StringTrim[module] === "", Return[evaluationFailure["LeanTacticTraceInput", "Give a Lean source file and its module name."], Block]];
    If[FileExistsQ[destination] || ! DirectoryQ[DirectoryName[destination]], Return[evaluationFailure["LeanTacticTraceOutput", "The output path must be new and its parent directory must exist."], Block]];
    project = Replace[OptionValue["ProjectDir"], Automatic :> leanFileRoot[input]];
    If[! StringQ[project] || ! DirectoryQ[project], Return[evaluationFailure["InvalidOption", "ProjectDir must be a directory."], Block]];
    setup = Replace[OptionValue["ModuleSetup"], {None -> "", File[path_String] :> ExpandFileName[path], _ -> $Failed}];
    If[! StringQ[setup] || setup =!= "" && FileType[setup] =!= File, Return[evaluationFailure["InvalidOption", "ModuleSetup must be None or a Lean module setup file."], Block]];
    theorems = Replace[
        theorems, {
            None -> {},
            All -> {""},
            name_String ? traceTheoremNameQ :> {name},
            names : {__String} /; AllTrue[names, traceTheoremNameQ] :> {StringRiffle[DeleteDuplicates[names], "\n"]},
            _ -> $Failed
        }
    ];
    If[theorems === $Failed, Return[evaluationFailure["InvalidOption", "Theorems must be None, All, a theorem name or a nonempty list of theorem names."], Block]];
    toolchain = leanToolchainDir[];
    function = If[theorems === {}, $traceModuleFn, $proofTraceFn];
    If[ ! StringQ[toolchain] || ! MatchQ[function, _LibraryFunction],
        Return[evaluationFailure["LeanTacticTraceUnavailable", "The pinned Lean toolchain and a LeanLink shim with tactic trace support are required."], Block]
    ];
    searchPath = If[StringQ[$traceSearchPath], $traceSearchPath, resolveSearchPath[ExpandFileName[project]]];
    searchPath = StringRiffle[DeleteDuplicates[Append[StringSplit[searchPath, $searchPathSeparator], FileNameJoin[{toolchain, "lib", "lean"}]]], $searchPathSeparator];
    staging = FileNameJoin[{DirectoryName[destination], ".leanlink-trace-" <> CreateUUID[]}];
    WithCleanup[
        result = Quiet[decodeWXF[function[input, module, searchPath, staging, setup, Sequence @@ theorems]]];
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
