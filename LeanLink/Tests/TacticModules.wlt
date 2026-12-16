BeginTestSection["TacticModules"]

(* Use a real installed module. The private declaration must have the
   original module's name. Only the newly checked declarations may be
   loaded, even if the installed copy is live at the same time. *)
VerificationTest[
    Block[{source, compiled, names, imports, check, installed, present, key = "Lean.RArray.size_ofFn", own = "LeanLinkOnlyHere"},
        source = "import Lean.Data.Format\nprivate theorem privateWitness : 1 = 1 := by rfl\ntheorem LeanLinkOnlyHere : 1 = 1 := by exact privateWitness\n";
        installed = LeanImport["Imports" -> {"Lean.Data.RArray"}, "Filter" -> key];
        If[! MatchQ[installed, _LeanEnvironment], Return[False, Block]];
        WithCleanup[
            compiled = Wolfram`LeanLink`Private`importLeanText[source, {"Lean", "Data", "RArray"}, "IncludeInternal" -> True];
            If[! MatchQ[compiled, _LeanEnvironment], Return[False, Block]];
            names = Keys[compiled];
            imports = Information[compiled, "Imports"];
            check = compiled[own]["KernelCheck"];
            present = Wolfram`LeanLink`Private`decodeWXF[Wolfram`LeanLink`Private`$listConstantKindsFn[Information[compiled, "Handle"], key]];
            KeyExistsQ[installed, key]
            && installed[key]["Module"] === "Lean.Data.RArray"
            && ! KeyExistsQ[installed, own]
            && MemberQ[names, own]
            && ! MemberQ[names, key]
            && AssociationQ[present]
            && ! KeyExistsQ[present, key]
            && AnyTrue[names, StringStartsQ[#, "_private.Lean.Data.RArray."] && StringEndsQ[#, ".privateWitness"]&]
            && MatchQ[imports, {_String}]
            && StringStartsQ[First[imports], "LeanLinkRecheck"]
            && compiled[own]["Module"] === First[imports]
            && compiled[own]["Axioms"] === {}
            && MatchQ[check, Success["KernelChecked", _]]
            && Last[check]["Module"] === First[imports]
            ,
            If[MatchQ[compiled, _LeanEnvironment], LeanFreeEnvironment[compiled]];
            LeanFreeEnvironment[installed]
        ]
    ]
    ,
    True
    ,
    TestID -> "Recompiling-a-package-module-keeps-private-names-and-loads-only-the-fresh-object"
]

VerificationTest[
    Quiet[Wolfram`LeanLink`Private`importLeanText["import Lean.Data.Format\ntheorem impossible : False := by rfl\n", {"Lean", "Data", "RArray"}], LeanImport::err],
    $Failed,
    TestID -> "Invalid-source-cannot-reuse-the-installed-module-with-the-same-name"
]

VerificationTest[
    Block[{source = "theorem justTheKernel (p : Prop) (h : p) : p := by exact h\n", lean},
        lean = LeanImportString[source, "LoadExtensions" -> False];
        If[! MatchQ[lean, _LeanEnvironment], Return[False, Block]];
        WithCleanup[
            MemberQ[Keys[lean], "justTheKernel"]
            && MatchQ[lean["justTheKernel"]["KernelCheck"], Success["KernelChecked", _]]
            && MatchQ[LeanImportString[source, "LoadExtensions" -> False, "PrepareEvaluation" -> True], Failure["NoExtensions", _]]
            ,
            LeanFreeEnvironment[lean]
        ]
    ]
    ,
    True
    ,
    TestID -> "Standalone-kernel-only-imports-can-check-proofs-and-refuse-evaluation"
]

EndTestSection[]
