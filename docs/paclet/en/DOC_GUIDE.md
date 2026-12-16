# LeanLink documentation guide

How to write the LeanLink documentation sources under `docs/paclet/en/` - the
`Template: Symbol` reference pages, the `Template: Guide` guide, and the
`Template: TechNote` tutorials. They are literate-markdown files that
[`build_docs.wls`](../../../build_docs.wls) turns into evaluated Wolfram notebooks with
PacletPage's `BuildPacletDocumentation`, which runs `MarkdownToNotebook` (MTN) on
each page. The notebooks land under `LeanLink/Documentation/English/`, and
[`release.wls`](../../../release.wls) publishes them as the
[documentation site](https://www.wolframcloud.com/obj/wolframinstitute/LeanLink).
This is the house style. It is adapted from the WolframParser doc guide and
overrides the upstream
[wolfram-symbol-page skill](https://github.com/sw1sh/MarkdownToNotebook/blob/main/skills/wolfram-symbol-page/SKILL.md)
where they disagree (noted inline).

## Build and inspect, always

Every page is a *twin*: the `.md` source and the evaluated `.nb` that MTN
builds from it. A page is not done until you have **built it and read back
every output cell**. Use an isolated, memory-limited build kernel. Run the following in the project directory on the build worker.

```
wolframscript -f build_docs.wls
```

`build_docs.wls` auto-discovers every `docs/paclet/en/**/*.md` whose frontmatter names a
page template, so a new page builds with no wiring. It uses PacletPage 0.3.113,
installed or in a checkout named by `PACLETPAGE_DIR` (see
[`pacletpage.wl`](../../../pacletpage.wl)). The `<!-- => ... -->` hint
after a cell is **author-facing only** - MTN strips HTML comments before
evaluating, so a hint is never checked against the real output. That is exactly
why you must read the built `.nb` back: the hint records what you *expect*, the
build produces what is *real*. Probe each example against the live paclet first
and paste the real result into the hint - a wrong hint is worse than none.

Prefix tutorial titles with their sequence number, as in `Title: 1. Getting
Started with LeanLink`. Keep that sequence in the guide's `RelatedTutorials`.
PacletPage uses the numbers to order the sidebar and shows the titles without them.
Iterating on one page is cheap: each page's notebook is cached under a key of its
source and the paclet's Wolfram Language code (`PacletInfo.wl`, `Kernel/`), so a
rebuild converts only the pages that changed. The key does not cover the native
shim: after rebuilding only the shim, run `wolframscript -file build_docs.wls --no-cache`.

## The native bridge must be live

Unlike a pure-kernel paclet, almost every LeanLink example calls into the Lean
runtime through a compiled LibraryLink shim. The build only works where:

- the platform dylib is present under
  `LeanLink/LibraryResources/<platform>/` (built by `build.sh`), and
- `elan` / `lake` are on `PATH` for any example that shells out to Lean
  ([LeanImport]() with a `"ProjectDir"`, [LeanExprGraph](), [LeanCallGraph]()).

[LeanImportString]() and the bundled `Examples.lean` environment work from the
dylib alone; the Mathlib pages additionally need the Mathlib that
[InstallMathlib]() installs (see *Gate the heavy examples*). If the shim is missing the build will fail loudly
rather than emit blank cells - that is intended.

## Where state threads: tutorials, not symbol pages

The examples of a page run in sequence, and where the context is reset depends on
the template:

- A **tutorial** (`Template: TechNote`) is one narrative and runs in **one
  context**: a [LeanEnvironment]() imported in `## Part 1` is still bound in
  `## Part 5`. Import an environment once near the top, then query it section by
  section. Do not redundantly re-import in each section, and do not reuse a name
  for two different environments across sections (the later binding wins for the
  rest of the notebook).
- Every other page - a **symbol page**, the **guide**, and the **resource
  definition** (`docs/paclet/en/ResourceDefinition.md`) - runs each section, and each example
  between `---` delimiters, in a **clean context**. Each one defines what it uses:
  a `## Scope` example that queries the bundled environment starts with its own
  `env = LeanImport[PacletObject["Wolfram/LeanLink"]["AssetLocation", "Examples"]];`.
  Cells under the same heading, with no `---` between them, share state.

A section that uses a name an earlier section defined renders an unevaluated
expression or a wrong value - `env["id_proof"]["ExprGraph"]` echoed back, or
`Information[env, ...]` describing the symbol `env` - while the page itself
converts fine. PacletPage reports it, and `build_docs.wls` stops, naming the page,
the heading, and the name.

A practical consequence of a tutorial's single context: a native
[LeanEnvironment]() handle stays valid for the life of one kernel, and importing a
*second* environment does not invalidate the first - so a tutorial that imports
`env`, then later imports `mathlibEnv`, then refers back to `env`, is fine.

## Symbols are autolinked, never bare backticks

Every symbol - **built-in ([FunctionCompile](), [Graph](), [Dataset](),
[Association](), [Failure]()) and paclet ([LeanImport](), [LeanState](),
[LeanTactic](), [LeanForall]())** - is a link, never a backticked code word.

- A bare mention is the inferred-link form `[LeanState]()` (empty parens; the
  converter resolves it to the ref page). Built-ins take the same form:
  `[FunctionCompile]()`, `[Dataset]()`.
- An inline *call* is code-styled **and** autolinked: write
  <code>[LeanTactic]()[*tac*][*state*]</code>, not `` `LeanTactic[tac][state]` ``
  and not plain `[LeanTactic]()`. Markdown forbids nested formatting inside a
  backtick span but processes markdown inside an inline `<code>` element, so the
  link renders inside the code style.
- Backticks are only for things that are *not* symbols: a **constant / theorem
  name** (`"mul_comm"`, `"id_proof"`, `"Nat.succ"`), a **binder kind**
  (`"explicit"`, `"implicit"`, `"instance"`), an **option value**
  (`"ProjectDir"`, `"Filter"`), a **tactic string** (`"intro P"`,
  `"exact h"`), a **Lean source fragment** (`∀ (P : Prop), P → P`), or a **path**
  (`LeanLink/Assets/`).
- If you link a paclet symbol that has no `docs/paclet/en/Symbols/<Name>.md` page,
  **create the page** in the same pass, so the link resolves.

## Argument names are italics, not math

In a `## Usage` signature and in prose, write argument names in *italics*:
<code>[LeanImport]()[*module*]</code>, <code>[LeanTerm]()[*assoc*]</code>. **Do
not** use the `$x$` math form - it renders as ugly inline LaTeX. (This overrides
the skill, which uses `$x_i$`.) Genuine mathematics in prose - a proposition
like $\forall P : \mathrm{Prop},\; P \to P$ in a tutorial heading - stays in
`$...$`; that is math, not an argument name.

## Cells: no ceremony, one output each

- **No `Needs`.** MTN loads the package from the frontmatter `Context:`
  (`Context: Wolfram``LeanLink```) before it evaluates the cells, so an example
  never needs <code>Needs["Wolfram``LeanLink```"]</code>.
- **Never hide what a main function returns.** A cell that calls [LeanImport](),
  [LeanImportString](), [LeanToTypeTheory](), [LeanState](), [LeanTactic]() or
  another function the page is about shows its result: the environment's
  summary box, the proof state, the generated source. Do not end it with `;` to
  ask the result something in the same cell; ask in the next cell. Only helpers
  stay hidden: paths, module names, file lists, definitions.
- **One output per cell.** Never show `{t["TypeForm"], t["TermForm"]}` to save a
  cell - split into two, each with its own caption.
- **Show the summary box, not its guts.** [LeanTerm](), [LeanEnvironment](),
  [LeanState](), and [LeanGoal]() each render as a summary box (icon + key
  fields). Display the object itself where the box aids the reader; do not reach
  into `term[[1]]` to pull out the raw [Association]().
- **Lean AST renders as Lean.** The expression heads ([LeanForall](),
  [LeanApp](), [LeanConst](), [LeanSort](), ...) carry box formatting, so
  `env["id_proof"]["Type"]` displays in Lean-source notation
  (`∀ (P : Prop), P → P`), not as raw `LeanForall[...]`. Show the expression; let
  the formatting do the work.

## Output that round-trips

- **Strings** - the `"TypeForm"` / `"TermForm"` pretty-prints, tactic strings,
  exported source - and **numbers**, **lists**, **[Failure]() objects**, the
  **Lean AST heads**, and the **summary boxes** all serialize and render in the
  `.nb`.
- A **bare [Association]()** (`<|...|>`) does *not* render cleanly; project it
  with [Dataset]() (the natural display for `["Parameters"]`) or [Normal]() /
  [Keys]() when you only need the shape.
- **Unicode is expected.** Lean output is full of `∀ λ → ↦ α ℕ ⊢ ¬ ∧ ∨`. These
  round-trip fine and are correct - do not "ASCII-ify" them in a hint or caption.
  (This is Lean's surface syntax, distinct from the WL *source* rule below.)
- **de Bruijn fallbacks.** A type shown in isolation - a single row of
  `["Parameters"]`, or [LeanExportString]() of a bare term - can print an
  unresolved bound variable as `#0` / `#1`. The full-theorem `"TypeForm"` resolves
  names cleanly, so prefer it when you want a readable type.

## WL source style inside cells

The code in a `wl` cell is real source and follows the
[Wolfram style guide](https://github.com/sw1sh/MarkdownToNotebook/blob/main/GUIDE.md):
no em dashes or `--` in comments, no decorative Unicode arrows (`->`, not `→`) in
WL code, and Standard color names / `LightDarkSwitched` for any graphics so an
output reads on both themes. The graph-producing examples ([ExprGraph](),
[CallGraph](), [LeanCallGraph]()) must not pin `Background -> White`.

## Headless rasterization caveat

A headless `wl` session **cannot rasterize** typeset boxes - `Rasterize` of a
`RawBoxes` / `Style` expression comes back all white. The converter writes every
notebook with `LightDark -> "Light"`, and the graph outputs (the Lean expression
and call graphs) stay graphics, not rasters, so the headless front end's dark
default never inverts them. If a page needs to show a typeset rendering,
verify it by exporting a PDF and converting with `sips`, not by `Rasterize`.

## Gate the heavy examples

Some examples need resources that may be absent on a given machine. Gate them so
the build degrades to an explanatory string instead of an error:

- **Mathlib** pages read the Mathlib that [InstallMathlib]() installs in its
  default directory, so run `InstallMathlib[]` once on the machine that builds the
  documentation. Guard on `MathlibInstallation[]["Status"] === "Ready"` and fall
  back to a one-line message, or to `<||>` for an environment, the pattern the
  [Exploring Mathlib](Tutorials/ExploringMathlib.md) tutorial uses. Never
  hardcode an absolute home path in a way that errors when it is missing, and
  never let a page run an installation: give an [InstallMathlib]() cell
  `#| eval: false`, or the build would download Mathlib. A page is cached by its
  source, not by what is installed: pages built before Mathlib was installed keep
  their fallback output until built again with `--no-cache`.
- **Slow scans** (the [Import Graph](Tutorials/ImportGraph.md) tutorial walks
  ~8000 files) are fine in a tutorial but keep them out of `## Basic Examples`
  on a Symbol page.

## The compiler-backed pages

[LeanCompile]() and [LeanToFunction]() lower a Lean term to a
[FunctionCompile]() function with the stock Wolfram compiler: `LeanCompile` of a
`Nat -> Nat -> Nat` definition compiles and runs, so their examples are
verified like any other. A dependent type, such as a `Vector Int n` signature,
has no compiler type and does not compile. The **Turing Machine** tutorial is
deferred; the standalone notebook linked from the README covers it for now.

## Page shape

- **Frontmatter**: `Template`, `Name`, `Context`, `Paclet`, `URI` (the `ref/`,
  `guide/`, or `tutorial/` path; the basename must match the URI tail),
  `Keywords`, and - for a Symbol page - `SeeAlso` and `RelatedGuides`.
- **Symbol page** (`Template: Symbol`): `## Usage` (the signature, one statement
  per paragraph), `## Details & Options` (bullets become Notes), then
  `## Basic Examples` / `## Scope` / `## Properties and Relations` /
  `## Possible Issues` / `## Neat Examples` as warranted. Each section, and each
  example between `---`, starts in a clean context, so it defines what it uses.
  Model a primary-API
  page on [Symbols/LeanImport.md](Symbols/LeanImport.md) or
  [Symbols/LeanTactic.md](Symbols/LeanTactic.md); a one-line AST constructor on
  [Symbols/LeanApp.md](Symbols/LeanApp.md).
- **Guide** (`Template: Guide`): an `## Abstract`, then `## Functions` as a list
  of `[Symbol]() one-line description` items under `### Subheadings`. Keep it
  curated, not exhaustive. Model on [Guides/LeanLink.md](Guides/LeanLink.md).
- **Tutorial** (`Template: TechNote`): one running environment carried deep
  across sections with real prose, like
  [Tutorials/LeanLinkIntro.md](Tutorials/LeanLinkIntro.md). Because state
  threads, import the environment once near the top and query it section by
  section.
