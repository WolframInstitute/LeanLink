(* ::Package:: *)

(* pacletpage.wl - what build_docs.wls and release.wls share: loading PacletPage
   (WolframInstitute/PacletPage) and the options LeanLink is built and published
   with, kept in one place so the two scripts cannot drift apart. *)

$repoDir = DirectoryName[$InputFileName]

(* The documentation's outputs and the released archive come from a released Wolfram Language, 15.0 now:
   wolframscript -f, never a prototype kernel, whatever else the machine has. *)

If[ StringContainsQ[$Version, "Prototype"],
    Print["FATAL: this kernel is ", $Version, ". Build and release with a released Wolfram Language, through wolframscript -f."];
    Exit[1]
]

$leanlinkDir = FileNameJoin[{$repoDir, "LeanLink"}]

$docsDir = FileNameJoin[{$repoDir, "docs", "paclet", "en"}]

(* The documentation site, and the paclet resource it is built around, belong to
   this account. PacletPage refuses to publish from a kernel connected as any
   other, and never connects by itself. *)

$siteAccount = "wolframinstitute@wolframinstitute.org"

(* A tutorial shares a context across sections. Each reference example
   starts with a clean context. Keep the converter version fixed so local
   builds and the published documentation give the same outputs. *)

$pacletPageVersion = "0.3.113"

$pacletPageResource = "https://www.wolframcloud.com/obj/wolframinstitute/DeployedResources/Paclet/WolframInstitute/PacletPage"

(* Use the same fixed PacletPage version as TypeTheory. A checkout can supply
   that version through PACLETPAGE_DIR. *)

loadPacletPage[] := Block[{dir = Environment["PACLETPAGE_DIR"], paclet},
    If[ StringQ[dir],
        If[ ! FileExistsQ[FileNameJoin[{dir, "PacletInfo.wl"}]],
            Print["FATAL: Missing PacletInfo.wl in PACLETPAGE_DIR ", dir];
            Exit[1]
        ];
        PacletDirectoryLoad[dir];
        paclet = PacletObject[File[dir]]
        ,
        paclet = First[PacletFind[{"WolframInstitute/PacletPage", $pacletPageVersion}], None]
    ];
    If[ ! MatchQ[paclet, _PacletObject] || paclet["Name"] =!= "WolframInstitute/PacletPage" || paclet["Version"] =!= $pacletPageVersion,
        Print["FATAL: PacletPage ", $pacletPageVersion, " is needed. Install it in a fresh kernel with"];
        Print["    PacletInstall[ResourceObject[\"", $pacletPageResource, "\"]]"];
        Print["or set PACLETPAGE_DIR to a PacletPage checkout."];
        Exit[1]
    ];
    Get[FileNameJoin[{paclet["Location"], "Kernel", "PacletPage.wl"}]];
    loadTypeTheory[];
    paclet["Version"]
]

(* The TypeTheory bridge's pages need WolframInstitute/TypeTheory: installed, or a paclet folder named by
   TYPETHEORY_DIR, as the test runners take it, so a build need not install one into the folder every kernel of
   the machine shares *)

loadTypeTheory[] := With[{dir = Environment["TYPETHEORY_DIR"]},
    If[ StringQ[dir],
        If[ ! DirectoryQ[dir],
            Print["FATAL: TYPETHEORY_DIR is not a directory: ", dir];
            Exit[1]
        ];
        PacletDirectoryLoad[dir]
    ]
]

(* The pages build from docs/paclet/en with PacletPage's defaults, on as many parallel kernels as
   PACLETPAGE_PARALLEL says when it is set: a page that misses the cache loads its Mathlib environment in
   a kernel of its own, several GB each, so a build sharing the machine sets a small count.

   The cache is the machine's, not the checkout's: LEANLINK_DOCS_CACHE, else LeanLink/Documentation in
   the user's cache, beside the shim copies, so that a release, which starts in a checkout of its own,
   starts from the pages and example results of the one before. Its keys leave out PacletInfo.wl's version
   ("CacheVersion" -> False), since no page shows it: a release that changes nothing but the version
   evaluates nothing again. They still have the checkout's path, which five of the paclet's definitions
   hold ($PacletRoot and those made from it), so a page built in another directory is evaluated again.
   PacletPage empties the cache's work directory when a build starts: build one at a time. *)

$docsCacheDirectory = Replace[Environment["LEANLINK_DOCS_CACHE"], {dir_String /; dir =!= "" :> dir, _ :> FileNameJoin[{$CacheBaseDirectory, "LeanLink", "Documentation"}]}]

$buildOptions = {
    "Source" -> $docsDir, "Parallel" -> Replace[
        Environment["PACLETPAGE_PARALLEL"],
        {count_String /; StringMatchQ[count, DigitCharacter..] && FromDigits[count] > 0 :> FromDigits[count], _ -> Automatic}
    ],
    "CacheDirectory" -> $docsCacheDirectory,
    "CacheVersion" -> False
}

(* A build is good when every page converted and no section reads a name that
   only an earlier section gave a value. PacletPage keeps such a page out of its
   cache, so every build reports it until it is fixed. *)

checkBuild[result_] := Block[{unevaluated},
    If[ ! AssociationQ[result],
        Print["FATAL: BuildPacletDocumentation gave ", Short[result, 2]];
        Exit[1]
    ];
    Print["pages: ", Length[result["Notebooks"]], " (", Length[result["Evaluated"]], " evaluated, ", Length[result["Cached"]], " cached)   definition: ", result["Definition"]];
    If[ result["Failed"] =!= {},
        Print["FAILED: ", result["Failed"]];
        Exit[1]
    ];
    unevaluated = Lookup[result, "Unevaluated", <||>];
    If[ Length[unevaluated] > 0,
        KeyValueMap[
            Function[{file, reports}, Print["UNEVALUATED ", FileNameTake[file], ": ", StringRiffle[Map[#["Heading"] <> " reads " <> StringRiffle[ToString /@ #["Symbols"], ", "]&, reports], "; "]]],
            unevaluated
        ];
        Exit[1]
    ]
]

buildAndCheck[opts___Rule] := checkBuild[WolframInstitute`PacletPage`BuildPacletDocumentation[$leanlinkDir, opts, Sequence @@ $buildOptions, Sequence @@ If[MemberQ[$ScriptCommandLine, "--no-cache"], {"UseCache" -> False}, {}]]]

$definitionFile = FileNameJoin[{$docsDir, "ResourceDefinition.md"}]

runPageKernel[file_String] := Block[{result},
    Print["Building ", FileNameTake[file]];
    result = RunProcess[Join[{"wolframscript", "-f", FileNameJoin[{$repoDir, "build_docs.wls"}], "--page", file}, Cases[$ScriptCommandLine, "--no-cache"]]];
    If[AssociationQ[result], Scan[Print, DeleteCases[StringTrim /@ Lookup[result, {"StandardOutput", "StandardError"}], ""]]];
    If[ ! AssociationQ[result] || result["ExitCode"] =!= 0,
        Print["FATAL: page kernel failed for ", file, " (", If[AssociationQ[result], result["ExitCode"], result], ")"];
        Exit[1]
    ]
]

(* Each worker writes its final notebook. PacletPage 0.3.107 can key the same page
   differently in a whole build, so a final whole build would evaluate pages again.
   The definition worker fills the file manifest after every other worker succeeds. *)
buildDocumentation[] := If[ MemberQ[$ScriptCommandLine, "--per-page"],
    Scan[runPageKernel, Select[FileNames["*.md", $docsDir, Infinity], FileNameTake[#] =!= "DOC_GUIDE.md" && # =!= $definitionFile&]];
    runPageKernel[$definitionFile]
    ,
    buildAndCheck[]
]

(* At load the kernel links the Lean runtime (libleanshared and its siblings,
   about 160 MB) from the user's own toolchain next to each shim. Those links must
   never reach the archive, which ships only the shims. *)

$resourceOptions = {"Exclude" -> {"LibraryResources/*/libleanshared*", "LibraryResources/*/libInit_shared*", "LibraryResources/*/libLake_shared*"}}

(* Feedback sent through the site's form is readable by the site's owner, by
   signed-in wolframinstitute.org accounts, and by the readers listed. *)

$siteOptions = {"FeedbackOptions" -> {"Domains" -> {"wolframinstitute.org"}, "Readers" -> {"nikm@wolfram.com"}}, "VersionLabel" -> True, "Footer" -> True, "SymbolsRail" -> True}
