/-
  code.lean — Unified Lean 4 graph extractor for proof analysis.

  Modes (first positional arg):
    expr      — Walk Expr trees, emit DOT with app/lam/forall/const/bvar nodes
    call      — Walk call dependencies via kernel env, emit DOT call graphs
    list      — Print available theorems/defs that can be graphed
    wxf-type  — Get type of a constant as WXF binary (WL BinaryDeserialize)
    wxf-value — Get value/proof of a constant as WXF binary
    wxf-const — Get full ConstantInfo as WXF binary
    wxf-list  — List constants as WXF Association
    evaluate  - Persistent JSON evaluation using imported modules

  Usage:
    lake env lean --run call_graphs/code.lean expr modus_ponens
    lake env lean --run call_graphs/code.lean wxf-type OneSidedTM.rule445_computesSucc
    lake env lean --run call_graphs/code.lean wxf-list +filter=rule445
-/

import Lean
import Lean.Elab.Frontend
set_option linter.deprecated false
open Lean

/- A worker owns one imported environment. Requests start from that environment,
   so local declarations and failed evaluations do not change later requests. -/
namespace LeanLinkEvaluator

open Lean

private def strings (request : Json) (key : String) : Except String (Array String) := do
  (← (request.getObjValD key).getArr?).mapM Json.getStr?

private def send (stdout : IO.FS.Stream) (response : Json) : IO Unit := do
  stdout.putStrLn ("LEANLINK_RESPONSE " ++ response.compress)
  stdout.flush

private def failure (id : Json) (message : String) : Json :=
  Json.mkObj [("id", id), ("ok", toJson false), ("error", toJson message)]

private def messages (state : Elab.Command.State) : IO String := do
  return String.intercalate "\n" (← state.messages.toList.mapM fun m => m.data.toString)

private def process (base : Elab.Command.State) (source : String) : IO Elab.Command.State := do
  let input := Parser.mkInputContext source "<LeanEvaluate>"
  return (← Elab.IO.processCommands input {} base).commandState

private def evaluate (base : Elab.Command.State) (request : Json) : IO Json := do
  let id := request.getObjValD "id"
  let expression ← IO.ofExcept ((request.getObjValD "expression").getStr?)
  let source ← IO.ofExcept ((request.getObjValD "source").getStr?)
  let opens ← IO.ofExcept (strings request "open")
  let marker := "LEANLINK_VALUE "
  let command := "#eval IO.println (\"" ++ marker ++
    "\" ++ (Lean.Json.arr #[Lean.toJson (" ++ expression ++ ")]).compress)"
  let command := if opens.isEmpty then command else
    "open " ++ String.intercalate " " opens.toList ++ " in\n" ++ command
  let state ← process base (source ++ "\n" ++ command)
  if state.messages.hasErrors then return failure id (← messages state)
  for message in state.messages.toList.reverse do
    let text ← message.data.toString
    if text.startsWith marker then
      let value ← IO.ofExcept (Json.parse (text.drop marker.length).toString)
      return Json.mkObj [("id", id), ("ok", toJson true), ("value", value)]
  return failure id "Lean did not return an evaluation result."

/-- Answers one request line. -/
def answer (base : Elab.Command.State) (stdout : IO.FS.Stream) (line : String) : IO Unit := do
  match Json.parse line with
  | .error e => send stdout (failure Json.null s!"unreadable request: {e}")
  | .ok request =>
    try
      send stdout (← evaluate base request)
    catch error =>
      send stdout (failure (request.getObjValD "id") error.toString)

/-- The line of `/proc/self/status` that names this process's parent, on Linux only. -/
def parent : IO (Option String) := do
  try
    return (← IO.FS.readFile "/proc/self/status").splitOn "\n" |>.find? (·.startsWith "PPid:")
  catch _ => return none

unsafe def run : IO Unit := do
  let kernel ← parent
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let setup ← IO.ofExcept (Json.parse (← stdin.getLine))
  let imports ← IO.ofExcept (strings setup "imports")
  let imports := (#["Lean.Data.Json", "Init.Data.Rat.Basic"] ++ imports).map fun name => { module := name.toName : Import }
  let env ← importModules imports {} (loadExts := true)
  let base ← process (Elab.Command.mkState env {} {})
    ("instance (priority := high) : Lean.ToJson Float where toJson x := Lean.Json.mkObj [(\"LeanLinkFloat\", Lean.toJson x.toBits.toNat)]\n" ++
      "instance (priority := high) : Lean.ToJson Rat where toJson x := Lean.Json.mkObj [(\"LeanLinkRational\", Lean.toJson (x.num, x.den))]")
  if base.messages.hasErrors then throw (IO.userError (← messages base))
  let base := { base with messages := {} }
  send stdout (Json.mkObj [("id", setup.getObjValD "id"), ("ok", toJson true)])
  -- Each request runs on a thread of its own. When the kernel that started the worker has exited or let it go, the
  -- worker exits at once, even in the middle of an evaluation that loops, which would otherwise run on, orphaned, until
  -- killed. The kernel sends a request only after the reply to the one before, or kills the worker, so requests do not
  -- overlap. A thread that waits for input holds the C library's lock of stdin, and exit waits for it with glibc 2.39
  -- (Ubuntu 24.04), so an evaluation that exits the process would hang until the time limit. On Linux, then, the end of
  -- the input is seen between requests only, and during one a change of the parent process says that the kernel exited.
  if kernel.isSome then
    let _ ← IO.asTask (prio := .dedicated) do
      while true do
        IO.sleep 500
        if (← parent) != kernel then IO.Process.exit 0
  while true do
    let line ← stdin.getLine
    if line.isEmpty then IO.Process.exit 0
    let request ← IO.asTask (prio := .dedicated) (answer base stdout line)
    if kernel.isSome then let _ ← IO.wait request

end LeanLinkEvaluator

-- ============================================================================
-- WXF serializer (Wolfram Exchange Format binary)
-- ============================================================================

namespace WXF

def header : ByteArray := ⟨#[56, 58]⟩  -- "8:"

def encodeVarint (n : Nat) : ByteArray :=
  if n < 128 then ⟨#[n.toUInt8]⟩
  else ⟨#[(n % 128).toUInt8 ||| 128]⟩ ++ encodeVarint (n / 128)

def symbol (name : String) : ByteArray :=
  let bytes := name.toUTF8
  ⟨#[115]⟩ ++ encodeVarint bytes.size ++ bytes

def wxfString (s : String) : ByteArray :=
  let bytes := s.toUTF8
  ⟨#[83]⟩ ++ encodeVarint bytes.size ++ bytes

def int8 (n : Int) : ByteArray := ⟨#[67, (n % 256).toNat.toUInt8]⟩

def int32 (n : Int) : ByteArray :=
  let v := n.toNat
  ⟨#[69, (v % 256).toUInt8, ((v/256) % 256).toUInt8,
       ((v/65536) % 256).toUInt8, ((v/16777216) % 256).toUInt8]⟩

def integer (n : Int) : ByteArray :=
  if -128 ≤ n && n ≤ 127 then int8 n else int32 n

def function (argCount : Nat) : ByteArray :=
  ⟨#[102]⟩ ++ encodeVarint argCount

def association (count : Nat) : ByteArray :=
  ⟨#[65]⟩ ++ encodeVarint count

def rule : ByteArray := ⟨#[45]⟩

def serialize (body : ByteArray) : ByteArray := header ++ body

def wlSymbol (name : String) : ByteArray := symbol ("Wolfram`LeanLink`" ++ name)

def wlFunction (head : ByteArray) (args : Array ByteArray) : ByteArray :=
  function args.size ++ head ++ args.foldl (· ++ ·) ByteArray.empty

def wlList (elems : Array ByteArray) : ByteArray :=
  wlFunction (symbol "List") elems

def wlAssociation (entries : Array (ByteArray × ByteArray)) : ByteArray :=
  association entries.size ++ entries.foldl (fun acc (k, v) => acc ++ rule ++ k ++ v) ByteArray.empty

def nameToWXF (n : Name) : ByteArray := wxfString n.toString

def binderInfoStr (bi : BinderInfo) : String := match bi with
  | .default => "default" | .implicit => "implicit"
  | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"

partial def levelToWXF (l : Level) : ByteArray := match l with
  | .zero => wlFunction (wlSymbol "LeanLevelZero") #[]
  | .succ i => wlFunction (wlSymbol "LeanLevelSucc") #[levelToWXF i]
  | .max a b => wlFunction (wlSymbol "LeanLevelMax") #[levelToWXF a, levelToWXF b]
  | .imax a b => wlFunction (wlSymbol "LeanLevelIMax") #[levelToWXF a, levelToWXF b]
  | .param n => wlFunction (wlSymbol "LeanLevelParam") #[nameToWXF n]
  | .mvar n => wlFunction (wlSymbol "LeanLevelMVar") #[nameToWXF n.name]

partial def exprToWXF (e : Expr) (depth : Nat := 100) : ByteArray :=
  if depth == 0 then wlFunction (wlSymbol "LeanTruncated") #[wxfString (toString e)]
  else match e with
  | .bvar idx => wlFunction (wlSymbol "LeanBVar") #[integer idx]
  | .fvar id => wlFunction (wlSymbol "LeanFVar") #[nameToWXF id.name]
  | .mvar id => wlFunction (wlSymbol "LeanMVar") #[nameToWXF id.name]
  | .sort level => wlFunction (wlSymbol "LeanSort") #[levelToWXF level]
  | .const name levels =>
    wlFunction (wlSymbol "LeanConst") #[nameToWXF name, wlList (levels.map levelToWXF).toArray]
  | .app fn arg =>
    wlFunction (wlSymbol "LeanApp") #[exprToWXF fn (depth-1), exprToWXF arg (depth-1)]
  | .lam name ty body bi =>
    wlFunction (wlSymbol "LeanLam") #[nameToWXF name, exprToWXF ty (depth-1),
      exprToWXF body (depth-1), wxfString (binderInfoStr bi)]
  | .forallE name ty body bi =>
    wlFunction (wlSymbol "LeanForall") #[nameToWXF name, exprToWXF ty (depth-1),
      exprToWXF body (depth-1), wxfString (binderInfoStr bi)]
  | .letE name ty val body _ =>
    wlFunction (wlSymbol "LeanLet") #[nameToWXF name, exprToWXF ty (depth-1),
      exprToWXF val (depth-1), exprToWXF body (depth-1)]
  | .lit (.natVal n) => wlFunction (wlSymbol "LeanLitNat") #[integer n]
  | .lit (.strVal s) => wlFunction (wlSymbol "LeanLitStr") #[wxfString s]
  | .proj typeName idx struct =>
    wlFunction (wlSymbol "LeanProj") #[nameToWXF typeName, integer idx, exprToWXF struct (depth-1)]
  | .mdata _ e => exprToWXF e (depth - 1)

def constantKind (ci : ConstantInfo) : String := match ci with
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

def constantToWXF (ci : ConstantInfo) : ByteArray :=
  let value := match ci.value? (allowOpaque := true) with
    | some v => exprToWXF v | none => wlFunction (wlSymbol "LeanNoValue") #[]
  wlFunction (wlSymbol "LeanConstant") #[
    nameToWXF ci.name, wxfString (constantKind ci), exprToWXF ci.type, value]

end WXF

-- ============================================================================
-- Shared utilities
-- ============================================================================

private def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

def isProjectName (_n : Name) : Bool := true

def isInternalName (n : Name) : Bool :=
  let s := n.toString
  hasSubstr s "._" || hasSubstr s ".match_" || hasSubstr s ".proof_" ||
  hasSubstr s "._uniq" || hasSubstr s ".brecOn" || hasSubstr s ".below" ||
  hasSubstr s ".casesOn" || hasSubstr s ".noConfusion"

def shortConstName (n : Name) : String :=
  let s := n.toString
  let s := match (s.splitOn "._@.") with | [base, _] => base | _ => s
  match (s.splitOn "._hyg.") with | [base, _] => base | _ => s

/-- Strip hygienic suffixes from binder names -/
def cleanBinderName (n : Name) : String :=
  if n.isAnonymous then "_"
  else
    let s := n.toString
    let s := match (s.splitOn "._@.") with | [base, _] => base | _ => s
    match (s.splitOn "._hyg.") with | [base, _] => base | _ => s

def getKind (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _  => "theorem"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "structure"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"

-- ============================================================================
-- Expr graph
-- ============================================================================

structure ExprNode where
  id : Nat
  label : String
  kind : String
  color : String

structure ExprEdge where
  src : Nat
  tgt : Nat
  label : String

structure ExprGraphData where
  nodes : Array ExprNode
  edges : Array ExprEdge
  expanded : Std.HashSet Name

-- Canonical metamathematics palette (Language`EquationalProofDump`
-- MetamathematicsStyleData), matching the Wolfram-side $headColor.
def exprKindColor : String → String
  | "app"     => "#e0c2ff"
  | "lam"     => "#d8e0a2"
  | "forallE" => "#ffe3af"
  | "letE"    => "#caf2ef"
  | "const"   => "#dbf2ca"
  | "bvar"    => "#f2f2f2"
  | "fvar"    => "#f2f2f2"
  | "mvar"    => "#f7cbc5"
  | "sort"    => "#ffc2ff"
  | "level"   => "#ffc2ff"
  | "lit"     => "#f7cbc5"
  | "proj"    => "#dbf2ca"
  | "mdata"   => "#e6e6e6"
  | _         => "#e6e6e6"

structure WalkCfg where
  env : Environment
  constDepth : Nat
  maxNodes : Nat
  showLevels : Bool := false

private def mkLeaf (gd : ExprGraphData) (label kind color : String) : ExprGraphData × Nat :=
  let id := gd.nodes.size
  ({ gd with nodes := gd.nodes.push { id, label, kind, color } }, id)

def walkLevel (gd : ExprGraphData) (l : Level) : ExprGraphData × Nat :=
  match l with
  | .zero   => mkLeaf gd "zero" "level" (exprKindColor "level")
  | .succ inner =>
    let id := gd.nodes.size
    let gd := { gd with nodes := gd.nodes.push { id, label := "succ", kind := "level", color := exprKindColor "level" } }
    let (gd, innerId) := walkLevel gd inner
    ({ gd with edges := gd.edges.push { src := id, tgt := innerId, label := "" } }, id)
  | .max l1 l2 =>
    let id := gd.nodes.size
    let gd := { gd with nodes := gd.nodes.push { id, label := "max", kind := "level", color := exprKindColor "level" } }
    let (gd, id1) := walkLevel gd l1
    let (gd, id2) := walkLevel gd l2
    ({ gd with edges := gd.edges.push { src := id, tgt := id1, label := "l" }
                                |>.push { src := id, tgt := id2, label := "r" } }, id)
  | .imax l1 l2 =>
    let id := gd.nodes.size
    let gd := { gd with nodes := gd.nodes.push { id, label := "imax", kind := "level", color := exprKindColor "level" } }
    let (gd, id1) := walkLevel gd l1
    let (gd, id2) := walkLevel gd l2
    ({ gd with edges := gd.edges.push { src := id, tgt := id1, label := "l" }
                                |>.push { src := id, tgt := id2, label := "r" } }, id)
  | .param name => mkLeaf gd s!"{name}" "level" (exprKindColor "level")
  | .mvar _     => mkLeaf gd "mvar" "level" (exprKindColor "level")

def attachLevels (parentId : Nat) (gd : ExprGraphData) (levels : List Level) : ExprGraphData :=
  (levels.zip (List.range levels.length)).foldl (fun gd (lvl, i) =>
    let (gd, lvlId) := walkLevel gd lvl
    { gd with edges := gd.edges.push { src := parentId, tgt := lvlId, label := s!"u{i}" } }
  ) gd

private partial def mkExprLeaf (gd : ExprGraphData) (e : Expr) : ExprGraphData × Nat :=
  match e with
  | .const name _ => mkLeaf gd s!"{shortConstName name}" "const" (exprKindColor "const")
  | .bvar idx     => mkLeaf gd s!"bvar {idx}" "bvar" (exprKindColor "bvar")
  | .fvar _       => mkLeaf gd "fvar" "fvar" (exprKindColor "fvar")
  | .mvar _       => mkLeaf gd "mvar" "mvar" (exprKindColor "mvar")
  | .sort _       => mkLeaf gd "Sort" "sort" (exprKindColor "sort")
  | .lit (.natVal n) => mkLeaf gd s!"lit {n}" "lit" (exprKindColor "lit")
  | .lit (.strVal s) => mkLeaf gd s!"lit \\\"{s}\\\"" "lit" (exprKindColor "lit")
  | .app fn _     => mkExprLeaf gd fn
  | .lam _ _ body _     => mkExprLeaf gd body
  | .forallE _ _ body _ => mkExprLeaf gd body
  | .letE _ _ _ body _  => mkExprLeaf gd body
  | .mdata _ inner      => mkExprLeaf gd inner
  | .proj _ _ struct    => mkExprLeaf gd struct

private def isLeafExpr : Expr → Bool
  | .const .. | .bvar .. | .fvar .. | .mvar .. | .sort .. | .lit .. => true
  | _ => false

partial def walkExpr (cfg : WalkCfg) (e : Expr) (gd : ExprGraphData)
    (depth : Nat) (cd : Nat) : ExprGraphData × Nat :=
  let go (child : Expr) (gd : ExprGraphData) : ExprGraphData × Nat :=
    if depth == 0 then mkExprLeaf gd child
    else if gd.nodes.size >= cfg.maxNodes then mkExprLeaf gd child
    else walkExpr cfg child gd (depth - 1) cd
  match e with
  | .const name levels =>
    let sn := shortConstName name
    if isProjectName name && !isInternalName name && cd > 0 && !gd.expanded.contains name then
      match cfg.env.find? name with
      | some ci =>
        match ci.value? (allowOpaque := true) with
        | some val =>
          let id := gd.nodes.size
          let node : ExprNode := { id, label := s!"{sn}", kind := "const", color := "#a6de7a" }
          let gd := { gd with nodes := gd.nodes.push node, expanded := gd.expanded.insert name }
          let (gd, bodyId) := if depth == 0 then mkExprLeaf gd val
                              else walkExpr cfg val gd (depth - 1) (cd - 1)
          let gd := { gd with edges := gd.edges.push { src := id, tgt := bodyId, label := "def" } }
          let gd := if cfg.showLevels then attachLevels id gd levels else gd
          (gd, id)
        | none => mkLeaf gd s!"{sn}" "const" (exprKindColor "const")
      | none => mkLeaf gd s!"{sn}" "const" (exprKindColor "const")
    else
      let col := if gd.expanded.contains name then "#edf8e4" else exprKindColor "const"
      if cfg.showLevels && !levels.isEmpty then
        let id := gd.nodes.size
        let gd := { gd with nodes := gd.nodes.push { id, label := s!"{sn}", kind := "const", color := col } }
        let gd := attachLevels id gd levels
        (gd, id)
      else mkLeaf gd s!"{sn}" "const" col
  | .bvar idx => mkLeaf gd s!"bvar {idx}" "bvar" (exprKindColor "bvar")
  | .fvar _   => mkLeaf gd "fvar" "fvar" (exprKindColor "fvar")
  | .mvar _   => mkLeaf gd "mvar" "mvar" (exprKindColor "mvar")
  | .sort level =>
    if cfg.showLevels then
      let id := gd.nodes.size
      let gd := { gd with nodes := gd.nodes.push { id, label := "Sort", kind := "sort", color := exprKindColor "sort" } }
      let (gd, lvlId) := walkLevel gd level
      ({ gd with edges := gd.edges.push { src := id, tgt := lvlId, label := "level" } }, id)
    else mkLeaf gd "Sort" "sort" (exprKindColor "sort")
  | .lit (.natVal n) => mkLeaf gd s!"lit {n}" "lit" (exprKindColor "lit")
  | .lit (.strVal s) => mkLeaf gd s!"lit \\\"{s}\\\"" "lit" (exprKindColor "lit")
  | .app fn arg =>
    let id := gd.nodes.size
    let gd := { gd with nodes := gd.nodes.push { id, label := "app", kind := "app", color := exprKindColor "app" } }
    let (gd, fnId) := go fn gd
    let (gd, argId) := go arg gd
    ({ gd with edges := gd.edges.push { src := id, tgt := fnId, label := "fn" }
                                |>.push { src := id, tgt := argId, label := "arg" } }, id)
  | .lam bname btype body _ =>
    let id := gd.nodes.size
    let bn := cleanBinderName bname
    let gd := { gd with nodes := gd.nodes.push { id, label := s!"λ {bn}", kind := "lam", color := exprKindColor "lam" } }
    let (gd, tyId) := go btype gd
    let (gd, bodyId) := go body gd
    ({ gd with edges := gd.edges.push { src := id, tgt := tyId, label := "type" }
                                |>.push { src := id, tgt := bodyId, label := "body" } }, id)
  | .forallE bname btype body _ =>
    let id := gd.nodes.size
    let bn := cleanBinderName bname
    let gd := { gd with nodes := gd.nodes.push { id, label := s!"∀ {bn}", kind := "forallE", color := exprKindColor "forallE" } }
    let (gd, tyId) := go btype gd
    let (gd, bodyId) := go body gd
    ({ gd with edges := gd.edges.push { src := id, tgt := tyId, label := "type" }
                                |>.push { src := id, tgt := bodyId, label := "body" } }, id)
  | .letE dn type value body _ =>
    let id := gd.nodes.size
    let dname := cleanBinderName dn
    let gd := { gd with nodes := gd.nodes.push { id, label := s!"let {dname}", kind := "letE", color := exprKindColor "letE" } }
    let (gd, tyId) := go type gd
    let (gd, valId) := go value gd
    let (gd, bodyId) := go body gd
    ({ gd with edges := gd.edges.push { src := id, tgt := tyId, label := "type" }
                                |>.push { src := id, tgt := valId, label := "val" }
                                |>.push { src := id, tgt := bodyId, label := "body" } }, id)
  | .mdata _ inner => walkExpr cfg inner gd depth cd
  | .proj typeName idx struct =>
    let id := gd.nodes.size
    let gd := { gd with nodes := gd.nodes.push { id, label := s!"proj {shortConstName typeName}.{idx}", kind := "proj", color := exprKindColor "proj" } }
    let (gd, sId) := go struct gd
    ({ gd with edges := gd.edges.push { src := id, tgt := sId, label := "struct" } }, id)

def exprGraphToDot (name : String) (gd : ExprGraphData) : String := Id.run do
  let mut lines : Array String := #[]
  lines := lines.push s!"digraph \"{name}\" \{"
  lines := lines.push "  rankdir=TB;"
  lines := lines.push "  node [shape=box, style=\"filled,rounded\", fontname=\"Menlo\", fontsize=8];"
  lines := lines.push "  edge [fontname=\"Menlo\", fontsize=6];"
  for n in gd.nodes do
    lines := lines.push s!"  \"n{n.id}\" [fillcolor=\"{n.color}\", label=\"{n.label}\", type=\"{n.kind}\"];"
  for e in gd.edges do
    lines := lines.push s!"  \"n{e.src}\" -> \"n{e.tgt}\" [label=\"{e.label}\"];"
  lines := lines.push "}"
  "\n".intercalate lines.toList

-- ============================================================================
-- Call graph
-- ============================================================================

def classifyEdge (ci : ConstantInfo) (callee : Name) : String :=
  let inType := ci.type.getUsedConstants.contains callee
  let inValue := match ci.value? (allowOpaque := true) with
    | some v => v.getUsedConstants.contains callee
    | none => false
  if inValue && inType then "term+type"
  else if inValue then "term"
  else if inType then "type"
  else "ref"

-- Source-level tactic parser

structure TacticInfo where
  tacticName : String
  index      : Nat
  refs       : List String
  deriving Inhabited

private def extractIdents (s : String) : List String := Id.run do
  let mut result : Array String := #[]
  let mut current : String := ""
  for c in s.toList do
    if c.isAlpha || c == '_' || (c.isDigit && !current.isEmpty) then
      current := current.push c
    else
      if current.length > 0 then
        result := result.push current
        current := ""
  if current.length > 0 then
    result := result.push current
  result.toList

private def tacticKeywords : List String :=
  ["simp", "rw", "rewrite", "exact", "apply", "have", "obtain",
   "refine", "use", "intro", "cases", "induction", "rcases",
   "constructor", "unfold", "delta", "norm_num", "ring", "omega",
   "native_decide", "decide", "ext", "funext", "calc", "conv", "show"]

private def builtinIdents : List String :=
  ["at", "with", "only", "by", "do", "fun", "let", "in", "if", "then",
   "else", "match", "true", "false", "rfl", "this", "h", "n", "m", "p",
   "k", "ih", "hn", "hc", "hlen", "fuel", "cfg", "heval", "hfb",
   "zero", "succ", "some", "none", "Or", "And", "Not", "Nat", "List",
   "Option", "String", "Bool", "Prop", "Type", "where", "return"]

def parseTactics (proofBody : String) : Array TacticInfo := Id.run do
  let lines := proofBody.splitOn "\n"
  let mut tactics : Array TacticInfo := #[]
  let mut idx : Nat := 0
  for line in lines do
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then continue
    let mut foundTactic := ""
    for kw in tacticKeywords do
      if trimmed.startsWith kw then
        let rest := trimmed.drop kw.length
        if rest.isEmpty || rest.front == ' ' || rest.front == '[' || rest.front == '(' || rest.front == '\n' then
          foundTactic := kw
          break
    if foundTactic.isEmpty then
      let stripped := (trimmed.dropWhile (fun c => c == '·' || c == '|' || c == ' ')).trimAscii.toString
      for kw in tacticKeywords do
        if stripped.startsWith kw then
          let rest := stripped.drop kw.length
          if rest.isEmpty || rest.front == ' ' || rest.front == '[' || rest.front == '(' then
            foundTactic := kw
            break
    if foundTactic.isEmpty then continue
    let argPart := (trimmed.dropWhile (· != ' ')).trimAscii.toString
    let allIdents := extractIdents argPart
    let refs := allIdents.filter fun id =>
      !builtinIdents.contains id && !tacticKeywords.contains id && id.length > 1
    tactics := tactics.push { tacticName := foundTactic, index := idx, refs := refs }
    idx := idx + 1
  tactics

def getSourceBody (env : Environment) (name : Name) (srcDir : String)
    : IO (Option String) := do
  let some modIdx := env.getModuleIdxFor? name | return none
  let modName := env.allImportedModuleNames[modIdx.toNat]!
  let modPath := modName.toString.replace "." "/"
  let filePath := s!"{srcDir}/{modPath}.lean"
  let contents ← try IO.FS.readFile filePath catch _ => return none
  let shortN := shortConstName name
  let lines := contents.splitOn "\n"
  let mut inDecl := false
  let mut bodyLines : Array String := #[]
  let mut foundBy := false
  for line in lines do
    if inDecl then
      let trimmed := line.trimAscii.toString
      if !trimmed.isEmpty && !line.startsWith " " && !line.startsWith "\t" &&
         !trimmed.startsWith "|" && !trimmed.startsWith "·" &&
         !trimmed.startsWith "--" then
        for pfx in ["theorem ", "def ", "instance ", "lemma ", "abbrev ",
                    "structure ", "class ", "inductive ", "section ",
                    "namespace ", "end ", "open ", "import ", "#",
                    "noncomputable "] do
          if trimmed.startsWith pfx then
            inDecl := false
            break
      if inDecl then
        bodyLines := bodyLines.push line
        if hasSubstr line ":= by" || hasSubstr line "by" then
          foundBy := true
    else
      if hasSubstr line s!"theorem {shortN}" || hasSubstr line s!"def {shortN}" ||
         hasSubstr line s!"lemma {shortN}" || hasSubstr line s!"abbrev {shortN}" then
        inDecl := true
        bodyLines := bodyLines.push line
        if hasSubstr line ":= by" then
          foundBy := true
  if bodyLines.isEmpty then return none
  return some ("\n".intercalate bodyLines.toList)

def buildTacticMap (body : String) : Std.HashMap String String := Id.run do
  let tactics := parseTactics body
  let mut m : Std.HashMap String String := {}
  for t in tactics do
    let tag := s!"{t.tacticName}_{t.index}"
    for ref in t.refs do
      if !m.contains ref then
        m := m.insert ref tag
  m

-- BFS call graph builder

structure EdgeInfo where
  src : Name
  tgt : Name
  label : String
  tactic : String

structure CallGraphData where
  edges : Array EdgeInfo
  nodes : Std.HashMap Name String

def buildCallGraph (env : Environment) (roots : Array Name)
    (tacticMaps : Std.HashMap Name (Std.HashMap String String))
    (maxDepth : Nat := 0) : CallGraphData := Id.run do
  let mut queue : List (Name × Nat) := roots.toList.map (·, 0)
  let mut visited : Std.HashSet Name := {}
  for r in roots do visited := visited.insert r
  let mut edges : Array EdgeInfo := #[]
  let mut nodes : Std.HashMap Name String := {}
  for r in roots do
    match env.find? r with
    | some ci => nodes := nodes.insert r (getKind ci)
    | none => nodes := nodes.insert r "unknown"
  while !queue.isEmpty do
    match queue with
    | [] => break
    | (name, depth) :: rest =>
      queue := rest
      match env.find? name with
      | none => continue
      | some ci =>
        let used := ci.getUsedConstantsAsSet
        let tacMap := tacticMaps.getD name {}
        for callee in used.toList do
          if !isProjectName callee then continue
          if isInternalName callee then continue
          if callee == name then continue
          let label := classifyEdge ci callee
          let calleeShort := shortConstName callee
          let tactic := tacMap.getD calleeShort ""
          edges := edges.push { src := name, tgt := callee, label, tactic }
          if !visited.contains callee then
            visited := visited.insert callee
            match env.find? callee with
            | some cci => nodes := nodes.insert callee (getKind cci)
            | none => nodes := nodes.insert callee "unknown"
            if maxDepth == 0 || depth + 1 < maxDepth then
              queue := queue ++ [(callee, depth + 1)]
  let mut seen : Std.HashSet (Name × Name) := {}
  let mut uniqueEdges : Array EdgeInfo := #[]
  for e in edges do
    let key := (e.src, e.tgt)
    if !seen.contains key then
      seen := seen.insert key
      uniqueEdges := uniqueEdges.push e
  { edges := uniqueEdges, nodes := nodes }

-- Call graph DOT output

def callNodeColor (kind : String) : String :=
  match kind with
  | "theorem" => "#caf2ef"
  | "def" => "#ffe3af"
  | "structure" => "#d8e0a2"
  | "inductive" => "#e0c2ff"
  | "constructor" => "#f7cbc5"
  | "axiom" => "#dbf2ca"
  | _ => "#ebebeb"

def callEdgeColor (label : String) : String :=
  match label with
  | "term" => "#404040"
  | "type" => "#999999"
  | "term+type" => "#4f908c"
  | "ref" => "#737373"
  | _ => "#404040"

def callGraphToDot (graphName : String) (gd : CallGraphData) : String := Id.run do
  let mut lines : Array String := #[s!"digraph \"{graphName}\" \{"]
  lines := lines.push "  rankdir=TB;"
  lines := lines.push "  node [shape=box, style=\"filled,rounded\", fontname=\"Menlo\", fontsize=8];"
  lines := lines.push "  edge [fontname=\"Menlo\", fontsize=6];"
  for (name, kind) in gd.nodes.toList do
    let sn := shortConstName name
    let color := callNodeColor kind
    lines := lines.push s!"  \"{sn}\" [fillcolor=\"{color}\", label=\"{sn}\", type=\"{kind}\"];"
  for e in gd.edges do
    let ss := shortConstName e.src
    let st := shortConstName e.tgt
    let color := callEdgeColor e.label
    let style := if e.label == "type" then "dashed" else "solid"
    let pw := if e.label == "term" || e.label == "term+type" then "1.5"
              else if e.label == "type" then "0.8" else "1.2"
    let tacAttr := if e.tactic.isEmpty then "" else s!", tactic=\"{e.tactic}\""
    lines := lines.push s!"  \"{ss}\" -> \"{st}\" [label=\"{e.label}\", style={style}, color=\"{color}\", penwidth={pw}, fontcolor=\"{color}\"{tacAttr}];"
  lines := lines.push "}"
  "\n".intercalate lines.toList

-- ============================================================================
-- List mode
-- ============================================================================

def listTheorems (env : Environment) (filterStr : String) : Array (Name × String) :=
  env.constants.fold (init := #[]) fun acc name ci =>
    if isInternalName name then acc
    else
      let s := name.toString
      if hasSubstr s "._" || hasSubstr s ".proof_" then acc
      else
        let kind := getKind ci
        if kind == "theorem" || kind == "def" then
          if filterStr.isEmpty || hasSubstr s filterStr then
            acc.push (name, kind)
          else acc
        else acc

-- ============================================================================
-- Main — unified entry point
-- ============================================================================

unsafe def main (args : List String) : IO Unit := do
  let mode := match args with
    | m :: _ => m
    | [] => "help"
  let rest := match args with
    | _ :: r => r
    | [] => []

  if mode == "evaluate" then
    LeanLinkEvaluator.run
    return

  if mode == "help" || mode == "--help" then
    IO.println "Usage: lake env lean --run code.lean <mode> [options] [roots...]"
    IO.println "Modes: expr, call, list, wxf-type, wxf-value, wxf-const, wxf-list, evaluate"
    IO.println "Options: +import=Module +constdepth=N +depth=N +maxnodes=N +showlevels +outdir=DIR +filter=STR"
    return

  Lean.initSearchPath (← Lean.findSysroot)

  -- Parse shared CLI args
  let mut outDir : Option String := none
  let mut constDepth : Nat := 1
  let mut walkDepth : Nat := 10000
  let mut maxNodes : Nat := 200000
  let mut showLevels : Bool := true
  let mut callDepth : Nat := 0
  let mut filterStr : String := ""
  let mut fileArgs : List String := []
  let mut importArgs : List String := []
  let mut rootArgs : List String := []
  for a in rest do
    if a.startsWith "+outdir=" then outDir := some s!"{a.drop 8}"
    else if a.startsWith "+constdepth=" then constDepth := s!"{a.drop 12}" |>.toNat!
    else if a.startsWith "+depth=" then
      if mode == "call" then callDepth := s!"{a.drop 7}" |>.toNat!
      else walkDepth := s!"{a.drop 7}" |>.toNat!
    else if a.startsWith "+maxnodes=" then maxNodes := s!"{a.drop 10}" |>.toNat!
    else if a == "+showlevels" then showLevels := true
    else if a == "-showlevels" then showLevels := false
    else if a.startsWith "+import=" then importArgs := importArgs ++ [s!"{a.drop 8}"]
    else if a.startsWith "+file=" then fileArgs := fileArgs ++ [s!"{a.drop 6}"]
    else if a.startsWith "+filter=" then filterStr := s!"{a.drop 8}"
    else rootArgs := rootArgs ++ [a]

  -- Load environment: either from raw .lean files or from module imports
  let env ← if !fileArgs.isEmpty then do
    -- Process raw .lean files: compile to .olean first, then import
    let tmpDir := s!"/tmp/leanlink_{(← IO.monoNanosNow)}"
    IO.FS.createDirAll tmpDir
    let mut env ← Lean.importModules #[] {} 0
    for fp in fileArgs do
      let fname := System.FilePath.fileName fp |>.getD fp
      let stem := if fname.endsWith ".lean" then (fname.dropEnd 5).toString else fname
      let modName := stem.toName
      let oleanPath := s!"{tmpDir}/{stem}.olean"
      -- Compile .lean to .olean using lean subprocess
      let leanBin := (← Lean.findSysroot).toString ++ "/bin/lean"
      let dir := System.FilePath.parent fp |>.getD "."
      let result ← IO.Process.output {
        cmd := leanBin
        args := #[fp, "-o", oleanPath]
        cwd := dir
      }
      if result.exitCode != 0 then
        IO.eprintln s!"WARNING: errors compiling {fp}: {result.stderr}"
      else
        Lean.searchPathRef.modify fun sp => tmpDir :: sp
        env ← Lean.importModules #[{ module := modName }] {} 0
    IO.eprintln s!"Processed {fileArgs.length} file(s)"
    pure env
  else do
    let modules : Array Import :=
      (importArgs.map fun m => ({ module := m.toName } : Import)).toArray
    let env ← Lean.importModules modules {} 0
    IO.eprintln "Environment loaded"
    pure env

  match mode with
  | "list" =>
    let results := listTheorems env filterStr
    for (name, kind) in results do
      IO.println s!"{kind}\t{name}"
    IO.eprintln s!"{results.size} entries"

  | "expr" =>
    let roots := rootArgs.map String.toName
    let cfg : WalkCfg := { env, constDepth, maxNodes, showLevels }
    let processRoot (root : Name) : IO (Option String) := do
      match env.find? root with
      | none => IO.eprintln s!"NOT FOUND: {root}"; return none
      | some ci =>
        match ci.value? (allowOpaque := true) with
        | none => IO.eprintln s!"NO VALUE: {root} (opaque/axiom)"; return none
        | some val =>
          let emptyGd : ExprGraphData := { nodes := #[], edges := #[], expanded := {} }
          let (gd, _) := walkExpr cfg val emptyGd walkDepth constDepth
          let sn := shortConstName root
          let dot := exprGraphToDot sn gd
          IO.eprintln s!"{sn}: {gd.nodes.size} nodes, {gd.edges.size} edges"
          return some dot
    match outDir with
    | some dir =>
      IO.FS.createDirAll dir
      for root in roots do
        if let some dot ← processRoot root then
          IO.FS.writeFile s!"{dir}/{shortConstName root}.dot" dot
      IO.eprintln "Done!"
    | none =>
      for root in roots do
        if let some dot ← processRoot root then
          IO.println dot

  | "call" =>
    let roots ← if rootArgs.isEmpty then do
      let allConsts := env.constants.fold (init := #[]) fun acc name _ =>
        if isProjectName name then
          let s := name.toString
          if s.endsWith "_computesSucc" || s.endsWith "_succ" then
            acc.push name
          else acc
        else acc
      pure allConsts
    else pure (rootArgs.map String.toName).toArray

    IO.eprintln "Parsing source files for tactic annotations..."
    let mut tacticMaps : Std.HashMap Name (Std.HashMap String String) := {}
    let allProjectNames := env.constants.fold (init := #[]) fun acc name _ =>
      if isProjectName name && !isInternalName name then acc.push name else acc
    for name in allProjectNames do
      let body ← getSourceBody env name "."
      match body with
      | some b =>
        if hasSubstr b ":= by" then
          let tm := buildTacticMap b
          if !tm.isEmpty then tacticMaps := tacticMaps.insert name tm
      | none => pure ()
    IO.eprintln s!"  Parsed tactic maps for {tacticMaps.size} declarations"

    match outDir with
    | some dir =>
      IO.FS.createDirAll dir
      for root in roots do
        let gd := buildCallGraph env #[root] tacticMaps callDepth
        let graphName := shortConstName root
        let dot := callGraphToDot graphName gd
        IO.FS.writeFile s!"{dir}/{graphName}.dot" dot
        IO.eprintln s!"  {graphName}: {gd.edges.size} edges, {gd.nodes.toList.length} nodes"
      let gd := buildCallGraph env roots tacticMaps callDepth
      let dot := callGraphToDot "combined" gd
      IO.FS.writeFile s!"{dir}/combined.dot" dot
      IO.eprintln "Done!"
    | none =>
      for root in roots do
        let gd := buildCallGraph env #[root] tacticMaps callDepth
        let graphName := shortConstName root
        let dot := callGraphToDot graphName gd
        IO.println dot

  | "wxf-type" =>
    let stdout ← IO.getStdout
    for root in rootArgs do
      let name := root.toName
      match env.find? name with
      | some ci =>
        let wxf := WXF.serialize (WXF.exprToWXF ci.type walkDepth)
        stdout.write wxf
      | none => IO.eprintln s!"ERROR: not found: {root}"

  | "wxf-value" =>
    let stdout ← IO.getStdout
    for root in rootArgs do
      let name := root.toName
      match env.find? name with
      | some ci =>
        match ci.value? (allowOpaque := true) with
        | some v =>
          let wxf := WXF.serialize (WXF.exprToWXF v walkDepth)
          stdout.write wxf
        | none => IO.eprintln s!"No value for: {root}"
      | none => IO.eprintln s!"ERROR: not found: {root}"

  | "wxf-const" =>
    let stdout ← IO.getStdout
    for root in rootArgs do
      let name := root.toName
      match env.find? name with
      | some ci =>
        let wxf := WXF.serialize (WXF.constantToWXF ci)
        stdout.write wxf
      | none => IO.eprintln s!"ERROR: not found: {root}"

  | "wxf-list" =>
    let stdout ← IO.getStdout
    let entries := env.constants.fold (init := #[]) fun acc name ci =>
      let nameStr := name.toString
      if filterStr == "" || (nameStr.splitOn filterStr).length > 1 then
        acc.push (WXF.wxfString nameStr, WXF.constantToWXF ci)
      else acc
    let wxf := WXF.serialize (WXF.wlAssociation entries)
    stdout.write wxf
    IO.eprintln s!"{entries.size} entries serialized"

  | other => IO.eprintln s!"Unknown mode: {other}. Use 'expr', 'call', 'list', 'wxf-type', 'wxf-value', 'wxf-const', or 'wxf-list'."
