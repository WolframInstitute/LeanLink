#!/usr/bin/env wolframscript
(* Build the LeanLink documentation with PacletPage: each docs/paclet/en/**/*.md page whose
   frontmatter names a page template (Symbol, Guide, TechNote) becomes a notebook
   under LeanLink/Documentation/English/, and docs/paclet/en/ResourceDefinition.md becomes
   LeanLink/ResourceDefinition.nb, the definition notebook submit.wls submits.
   Other markdown (DOC_GUIDE.md) is skipped. No cloud login is needed.

   The build fails on a page that did not convert, and on a section that reads a
   name only an earlier section gave a value (see checkBuild in pacletpage.wl).

   A page is converted again only when its source or the paclet's Wolfram Language
   code it uses (Kernel/, PacletInfo.wl but for its version) has changed, or when it
   is built in another directory. The native shim is not part of that: after
   rebuilding only the shim, pass --no-cache to evaluate every example again. The
   cache is the machine's and outlives the checkout (LEANLINK_DOCS_CACHE, else
   LeanLink/Documentation under $CacheBaseDirectory; see pacletpage.wl).

   When every page is evaluated again, as after a change to Kernel/, the Mathlib pages
   load environments of several GB in each of PacletPage's parallel kernels, past 24 GB
   in all. --per-page evaluates each page in a kernel of its own, one after another, into
   the cache (each needs under 4 GB), then builds everything from the cache.

   With --no-cache as well, --per-page evaluates every page again.

   Run with wolframscript of a released Wolfram Language (15.0), which the pages'
   own kernels are started with too; a prototype kernel is refused:

       wolframscript -file build_docs.wls [--no-cache]
       wolframscript -file build_docs.wls --per-page [--no-cache]
*)

Get[FileNameJoin[{DirectoryName[$InputFileName], "pacletpage.wl"}]]

Print["PacletPage ", loadPacletPage[]]

(* the pages, by file name, but the author notes and the definition, which the whole build makes *)
documentationPages[] := Select[FileNameTake /@ FileNames["*.md", $docsDir, Infinity], Function[page, ! MemberQ[{"DOC_GUIDE.md", "ResourceDefinition.md"}, page]]]

(* one page, evaluated in this kernel, into the cache: what --per-page runs for each page *)
buildPage[page_String] := With[{result = WolframInstitute`PacletPage`BuildPacletDocumentation[$leanlinkDir, "Files" -> page, "Parallel" -> False, "Definition" -> None, Sequence @@ If[MemberQ[$ScriptCommandLine, "--no-cache"], {"UseCache" -> False}, {}], Sequence @@ $buildOptions]},
    Print[page, ": ", If[AssociationQ[result], {Length[result["Evaluated"]], " evaluated, failed ", result["Failed"]}, result]];
    If[! AssociationQ[result] || result["Failed"] =!= {}, Exit[1]]
]

Which[
    MemberQ[$ScriptCommandLine, "--page"],
        buildPage[First[Select[$ScriptCommandLine, StringEndsQ[".md"]]]]
    ,
    MemberQ[$ScriptCommandLine, "--per-page"],
        Scan[
            Function[page, Print[StringTrim[RunProcess[Join[{"wolframscript", "-file", $InputFileName, "--page", page}, Cases[$ScriptCommandLine, "--no-cache"]], "StandardOutput"]]]],
            documentationPages[]
        ];
        buildDocumentation[True]
    ,
    True,
        buildDocumentation[]
]

Print["done"]
