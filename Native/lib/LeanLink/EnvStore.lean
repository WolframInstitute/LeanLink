/-
  Environment store — manages loaded Lean Environments keyed by opaque IDs.
  Provides @[export] entry points for loading/freeing envs and querying them.
-/
import Lean
import LeanLink.WXF

set_option linter.deprecated false
-- Lean 4.30+ errors on @[export] decls whose params carry @& (borrow)
-- annotations. The C shim treats these args as owned (consumed), so ignore the
-- annotations to keep that ABI -- the same behaviour rc6 generated.
set_option compiler.ignoreBorrowAnnotation true
open Lean

namespace LeanLink

-- ============================================================================
-- Global environment store
-- ============================================================================

/-- Global mutable store of loaded environments, keyed by UInt64 handle. -/
private initialize envStore : IO.Ref (Std.HashMap UInt64 Environment) ← IO.mkRef {}

/-- Global counter for generating unique handles. -/
private initialize nextHandle : IO.Ref UInt64 ← IO.mkRef 1

/-- The search path each environment was loaded with, by handle. A kernel check
    imports a module's imports again, and a later load may have replaced the global
    search path with one that does not reach them. -/
private initialize searchPathStore : IO.Ref (Std.HashMap UInt64 SearchPath) ← IO.mkRef {}

-- ============================================================================
-- Internal helpers
-- ============================================================================

/-- The modules already read into this process, as the importer's state after importing a list of
    modules, by the .olean files of that list. Lean maps an .olean at the address it was saved for, and a
    second import of the same file finds the address taken and copies the file into the heap instead,
    never to be freed: 0.37 GB for each import of Init's modules. The importer skips a module its state
    already has, so an import that starts from the state of its modules' own imports reads only the
    modules that are new. -/
private initialize importStateStore : IO.Ref (Std.HashMap String ImportState) ← IO.mkRef {}

/-- What names a list of imports: the .olean file of each, with its size and the time it was written, so
    a module built again, or another of the same name on another search path, is read afresh. -/
def importKey (imports : Array Import) : IO String := do
  let mut key := ""
  for i in imports do
    let file ← findOLean i.module
    let data ← file.metadata
    key := key ++ s!"{file}|{data.byteSize}|{data.modified.sec}.{data.modified.nsec};"
  return key

/-- The importer's state after importing `imports`, read once for the same files. -/
def importState (imports : Array Import) : IO ImportState := do
  let key ← importKey imports
  if let some state := (← importStateStore.get)[key]? then return state
  let (_, state) ← (importModulesCore imports).run
  importStateStore.modify (·.insert key state)
  return state

/-- The environment of `modules`, as `importModules` gives it, but starting from the state of the
    modules' own imports, which earlier imports share: for a module compiled from a source string, only
    its own .olean is read. The importer's state does not depend on `loadExts`, so imports with and
    without extensions share it. -/
def importShared (modules : Array Import) (loadExts : Bool := true) : IO Environment := do
  let mut dependencies : Array Import := #[]
  for m in modules do
    let (data, _) ← readModuleData (← findOLean m.module)
    dependencies := dependencies ++ data.imports
  withImporting do
    let base ← importState dependencies
    let (_, state) ← (importModulesCore modules).run base
    finalizeImport state modules {} 0 (leakEnv := false) (loadExts := loadExts)

/-- Why the last load failed, in Lean's words, for LeanImport's message: what the shim prints on
    standard error reaches neither a notebook nor EvaluationData. Empty after a load that worked. -/
private initialize lastLoadError : IO.Ref String ← IO.mkRef ""

/-- Load an environment from module imports with a given search path. Without `loadExts` the
    environment has its constants but none of the extensions' state (notation, simp sets, instances), which
    is enough for reading constants and the TypeTheory bridge, and skips what dominates a large import. -/
def loadEnv (imports : Array String) (searchPath : String) (loadExts : Bool := true) : IO Environment := do
  -- Build search path from user-provided paths
  -- the separator of the platform: ";" on Windows, whose paths hold ":" after the drive letter
  let separator := System.SearchPath.separator.toString
  let userPaths : List System.FilePath := (searchPath.splitOn separator).filter (· ≠ "") |>.map (⟨·⟩)
  -- Also check environment variables for additional paths
  let leanPath ← IO.getEnv "LEAN_PATH"
  let libPaths : List System.FilePath := match leanPath with
    | some lp => (lp.splitOn separator).filter (· ≠ "") |>.map (⟨·⟩)
    | none => []
  Lean.searchPathRef.set (userPaths ++ libPaths)
  -- Import modules
  let modules : Array Import := imports.map fun m => { module := m.toName }
  -- loadExts fills the environment extensions from the imported data: notation
  -- (unexpanders, parenthesizers), simp sets, instances. That runs imported
  -- initializers through the interpreter, which must be enabled before every
  -- import: importModules turns it off again when it finishes (withImporting),
  -- and it runs each module's initializers at most once per process. Regions
  -- are never freed (freeEnvExport only drops the handle), as that requires.
  if loadExts then unsafe Lean.enableInitializersExecution
  importShared modules loadExts

/-- The environment loaded under a handle, with the search path it was loaded with. -/
def loadedEnvironment? (handle : UInt64) : IO (Option (Environment × Option SearchPath)) := do
  let some env := (← envStore.get)[handle]? | return none
  return some (env, (← searchPathStore.get)[handle]?)

-- ============================================================================
-- Exported C API
-- ============================================================================

/-- Initialize the Lean runtime. Must be called once before any other function.
    Returns 0 on success. -/
@[export leanlink_init]
def initLeanLink : IO UInt32 := do
  return 0

/-- A proof state is a persistent branch of the owning Lean environment.
    Keep the root and its type so an empty goal list alone cannot certify it. -/
structure ProofState where
  handle : UInt64
  theoremName : Name
  -- The path is persistent. Different tactics can be tried on the same
  -- original state, and releasing its environment drops the whole tree.
  parent : UInt64 := 0
  command : String := ""
  axioms : Array Name := #[]
  root : MVarId
  type : Expr
  levels : List Name
  env : Environment
  metaState : Meta.State
  coreState : Core.State
  goals : List MVarId

/-- Global mutable store of proof states, keyed by UInt64 ID. -/
private initialize proofStore : IO.Ref (Std.HashMap UInt64 ProofState) ← IO.mkRef {}

/-- Counter for proof state IDs. -/
private initialize nextProofId : IO.Ref UInt64 ← IO.mkRef 1

def storedProofState? (handle id : UInt64) : IO (Option ProofState) := do
  let some ps := (← proofStore.get)[id]? | return none
  if ps.handle != handle then return none
  return some ps

-- Imports requested without extensions keep the small MetaM interpreter.
-- Do not load or run an imported tactic extension behind the caller's back.
private initialize withoutExtensions : IO.Ref (Std.HashSet UInt64) ← IO.mkRef {}

/-- Keep the environment and the matching import path together. An interactive
    native decision can also own a short-lived handle until its dependencies
    have been checked. The original environment is unchanged. -/
def storeEnvironment (env : Environment) (withExtensions := true) : IO UInt64 := do
  let handle ← nextHandle.get
  nextHandle.set (handle + 1)
  envStore.modify fun m => m.insert handle env
  let searchPath ← Lean.searchPathRef.get
  searchPathStore.modify fun m => m.insert handle searchPath
  if !withExtensions then withoutExtensions.modify (·.insert handle)
  return handle

/-- Load an environment from comma-separated imports and colon-separated search paths, with the
    extensions' state when `loadExts` is not 0. Returns a handle (UInt64) for the loaded environment.
    Returns 0 on failure, with Lean's reason kept for `leanlink_last_load_error`. -/
@[export leanlink_load_env]
def loadEnvExport (importsStr : @& String) (searchPathStr : @& String) (loadExts : UInt8) : IO UInt64 := do
  let imports := (importsStr.splitOn ",").toArray.filter (· ≠ "")
  lastLoadError.set ""
  try
    let env ← loadEnv imports searchPathStr (loadExts != 0)
    storeEnvironment env (loadExts != 0)
  catch e =>
    lastLoadError.set (toString e)
    IO.eprintln s!"[LeanLink] loadEnv error: {e}"
    return 0

/-- Why the last `leanlink_load_env` failed, as a WXF string, empty when it did not. -/
@[export leanlink_last_load_error]
def lastLoadErrorExport : IO ByteArray := do
  return WXF.serialize (WXF.string (← lastLoadError.get))

/-- What tells one environment from another, for comparing an import that shares modules already read with
    Lean's own: the numbers of constants and modules, a hash of every constant's name and type that does
    not depend on their order, and the sizes of the extension states an elaborator reads, instances, simp
    lemmas and syntax kinds. -/
def fingerprint (env : Environment) : ByteArray :=
  let (count, hash) := env.constants.fold (init := (0, (0 : UInt64))) fun (count, hash) name ci =>
    (count + 1, hash + mixHash (Hashable.hash name) (Hashable.hash ci.type))
  WXF.serialize (WXF.wlAssociation #[
    (WXF.string "Constants", WXF.integer count),
    (WXF.string "Modules", WXF.integer env.allImportedModuleNames.size),
    (WXF.string "Hash", WXF.integer hash.toNat),
    (WXF.string "Instances", WXF.integer (Meta.instanceExtension.getState env).instanceNames.toList.length),
    (WXF.string "SimpLemmas", WXF.integer (Meta.simpExtension.getState env).lemmaNames.toList.length),
    (WXF.string "SyntaxKinds", WXF.integer (Parser.parserExtension.getState env).kinds.toList.length)])

/-- The fingerprint of a loaded environment. -/
@[export leanlink_fingerprint]
def fingerprintExport (handle : UInt64) : IO ByteArray := do
  let some env := (← envStore.get)[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  return fingerprint env

/-- The fingerprint of the environment Lean's own `importModules` gives for comma-separated imports, read
    afresh and not kept: what a loaded environment's is compared with. -/
@[export leanlink_fresh_fingerprint]
def freshFingerprintExport (importsStr : @& String) (searchPathStr : @& String) : IO ByteArray := do
  let separator := System.SearchPath.separator.toString
  let userPaths : List System.FilePath := (searchPathStr.splitOn separator).filter (· ≠ "") |>.map (⟨·⟩)
  Lean.searchPathRef.set userPaths
  let modules : Array Import := ((importsStr.splitOn ",").toArray.filter (· ≠ "")).map fun m => { module := m.toName }
  unsafe Lean.enableInitializersExecution
  match (← (Lean.importModules modules {} 0 (loadExts := true)).toBaseIO) with
  | .ok env => return fingerprint env
  | .error e => return WXF.serialize (WXF.string s!"ERROR: {e}")

/-- Free a previously loaded environment. -/
@[export leanlink_free_env]
def freeEnvExport (handle : UInt64) : IO Unit := do
  envStore.modify fun m => m.erase handle
  searchPathStore.modify fun m => m.erase handle
  withoutExtensions.modify (·.erase handle)
  proofStore.modify fun m => m.filter fun _ ps => ps.handle != handle

/-- List theorems/constants in the environment, filtered by prefix.
    Returns WXF-encoded Association: <|name -> LeanConstant[...], ...|> -/
@[export leanlink_list_theorems]
def listTheoremsExport (handle : UInt64) (filterStr : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let filter := filterStr.trimAscii.toString
  let entries := env.constants.fold (init := #[]) fun acc name ci =>
    let nameStr := name.toString
    if filter == "" || (nameStr.splitOn filter).length > 1 then
      acc.push (WXF.string nameStr, WXF.constantToWXF ci)
    else acc
  return WXF.serialize (WXF.wlAssociation entries)

/-- List constant names only (no types/values), filtered by substring.
    Returns WXF-encoded List of strings. Much faster than listTheorems for large envs. -/
@[export leanlink_list_constant_names]
def listConstantNamesExport (handle : UInt64) (filterStr : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let filter := filterStr.trimAscii.toString
  let names := env.constants.fold (init := #[]) fun acc name _ci =>
    let nameStr := name.toString
    if filter == "" || (nameStr.splitOn filter).length > 1 then
      acc.push (WXF.string nameStr)
    else acc
  return WXF.serialize (WXF.wlList names)

/-- List constant names with their kinds, filtered by substring.
    Returns WXF-encoded Association: <|name -> kind, ...|>. No type/term serialization. -/
@[export leanlink_list_constant_kinds]
def listConstantKindsExport (handle : UInt64) (filterStr : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let filter := filterStr.trimAscii.toString
  let entries := env.constants.fold (init := #[]) fun acc name ci =>
    let nameStr := name.toString
    if filter == "" || (nameStr.splitOn filter).length > 1 then
      acc.push (WXF.string nameStr, WXF.string (WXF.constantKind ci))
    else acc
  return WXF.serialize (WXF.wlAssociation entries)

/-- `pattern` occurs in `bytes`, both UTF-8: for the ASCII patterns of internal names, comparing bytes is comparing
    characters. -/
def bytesContain (bytes pattern : ByteArray) : Bool := Id.run do
  if pattern.size > bytes.size then return false
  for i in [0:bytes.size - pattern.size + 1] do
    let mut j := 0
    while j < pattern.size && bytes.get! (i + j) == pattern.get! j do
      j := j + 1
    if j == pattern.size then return true
  return false

/-- The constants listConstantKinds gives, those whose names contain any of the patterns, one per line, apart:
    <|"Public" -> <|name -> kind, ...|>, "Internal" -> <|name -> kind, ...|>|>, each in listConstantKinds' order. The
    Wolfram Language took 7 µs a name to test them, a second for an import of Mathlib's integers. -/
@[export leanlink_list_constant_kinds_split]
def listConstantKindsSplitExport (handle : UInt64) (filterStr : @& String) (patternsStr : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let filter := filterStr.trimAscii.toString
  let patterns := ((patternsStr.splitOn "\n").filter (· ≠ "")).toArray.map String.toUTF8
  let (shown, internal) := env.constants.fold (init := ((#[] : Array (ByteArray × ByteArray)), (#[] : Array (ByteArray × ByteArray))))
    fun (shown, internal) name ci =>
      let nameStr := name.toString
      if filter == "" || (nameStr.splitOn filter).length > 1 then
        let entry := (WXF.string nameStr, WXF.string (WXF.constantKind ci))
        let bytes := nameStr.toUTF8
        if patterns.any (bytesContain bytes ·) then (shown, internal.push entry) else (shown.push entry, internal)
      else (shown, internal)
  return WXF.serialize (WXF.wlAssociation #[(WXF.string "Public", WXF.wlAssociation shown), (WXF.string "Internal", WXF.wlAssociation internal)])

/-- Get the type of a constant as WXF-encoded Lean expression. -/
@[export leanlink_get_type]
def getTypeExport (handle : UInt64) (constName : @& String) (depth : UInt32) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let name := WXF.nameOfString constName
  match env.find? name with
  | some ci => return WXF.serialize (WXF.exprToWXF ci.type depth.toNat)
  | none => return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")

/-- Get the value/proof of a constant as WXF-encoded Lean expression. -/
@[export leanlink_get_value]
def getValueExport (handle : UInt64) (constName : @& String) (depth : UInt32) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let name := WXF.nameOfString constName
  match env.find? name with
  | some ci =>
    match ci.value? true with -- allowOpaque := true: Lean 4.30 gates theorem/opaque proofs behind it
    | some v => return WXF.serialize (WXF.exprToWXF v depth.toNat)
    | none => return WXF.serialize (WXF.string s!"No value for: {constName}")
  | none => return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")

/-- Get the type of a constant as WXF, each subterm Lean shares written once
    (WXF.exprToSharedWXF): the form the TypeTheory bridge reads. -/
@[export leanlink_get_type_shared]
def getTypeSharedExport (handle : UInt64) (constName : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let name := WXF.nameOfString constName
  match env.find? name with
  | some ci => return WXF.serialize (WXF.exprToSharedWXF ci.type)
  | none => return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")

/-- Get the value/proof of a constant as WXF, each subterm Lean shares written once:
    an omega proof of a few thousand distinct subterms can be tens of millions written out. -/
@[export leanlink_get_value_shared]
def getValueSharedExport (handle : UInt64) (constName : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let name := WXF.nameOfString constName
  match env.find? name with
  | some ci =>
    match ci.value? true with -- allowOpaque := true: Lean 4.30 gates theorem/opaque proofs behind it
    | some v => return WXF.serialize (WXF.exprToSharedWXF v)
    | none => return WXF.serialize (WXF.string s!"No value for: {constName}")
  | none => return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")

/-- The types and values of the constants named, one per line, as one table
    (WXF.fieldsTable): each subterm the constants share is written once. -/
@[export leanlink_get_fields_table]
def getFieldsTableExport (handle : UInt64) (constNames : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let mut fields : Array (Expr × Option Expr) := #[]
  for constName in (constNames.splitOn "\n").filter (· ≠ "") do
    match env.find? (WXF.nameOfString constName) with
    | some ci => fields := fields.push (ci.type, ci.value? true) -- allowOpaque := true, as for the values above
    | none => return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")
  return WXF.serialize (WXF.fieldsTable fields)

-- ============================================================================
-- The TypeTheory bridge's cone
-- ============================================================================

/-- The constants a constant mentions, in the order getUsedConstantsExport gives
    them: its type's, its value's, then the others its declaration refers to. -/
def bridgeUsed (ci : ConstantInfo) : Array Name :=
  let value := ci.value? true
  let typeNames := ci.type.getUsedConstants
  let valueNames := match value with
    | some v => v.getUsedConstants
    | none => #[]
  let typeSet : NameHashSet := typeNames.foldl (fun s n => s.insert n) {}
  let valueSet : NameHashSet := valueNames.foldl (fun s n => s.insert n) {}
  -- the others ConstantInfo.getUsedConstantsAsSet adds for a constant without a value, in the order of
  -- that set, a NameSet ordered by Name.quickCmp, without walking the type and value again
  let extras : List Name := match value, ci with
    | some _, _ => []
    | none, .inductInfo v => v.ctors
    | none, .ctorInfo v => [v.name]
    | none, .recInfo v => v.all
    | none, _ => []
  let structural := (extras.filter fun n => !(typeSet.contains n || valueSet.contains n)).toArray.qsort fun a b => Name.quickCmp a b == .lt
  typeNames ++ valueNames ++ structural

/-- Whether a string literal occurs, which the kernel reads as String.ofList of its characters. -/
def bridgeHasString (ci : ConstantInfo) : Bool :=
  let hasString (e : Expr) : Bool := (e.find? fun | .lit (.strVal _) => true | _ => false).isSome
  hasString ci.type || (ci.value? true).any hasString

def bridgeFind (env : Environment) (n : Name) : Except String ConstantInfo :=
  match env.find? n with
  | some ci => .ok ci
  | none => .error s!"Lean has no constant {n}."

/-- An inductive block's types, the constructors of each in order, and its recursors:
    X.rec for each type, then X.rec_k for each type nested in the first's block. -/
def bridgeBlock (env : Environment) (first : Name) : Except String (List Name × List Name × List Name) := do
  let .inductInfo v ← bridgeFind env first | .error s!"{first} is not an inductive type."
  let constructors ← v.all.mapM fun t => do
    let .inductInfo tv ← bridgeFind env t | .error s!"{t} is not an inductive type."
    pure tv.ctors
  let recursors := v.all.map (Name.str · "rec") ++ (List.range v.numNested).map fun k => Name.str v.all.head! s!"rec_{k + 1}"
  return (v.all, constructors.flatten, recursors)

/-- The first type of the block a constant is declared with, for an inductive type, a
    constructor or a recursor; Quot for the quotient constants; the constant otherwise. -/
def bridgePrimary (env : Environment) (n : Name) : Except String Name := do
  match ← bridgeFind env n with
  | .inductInfo v => return v.all.head!
  | .ctorInfo v =>
    let .inductInfo i ← bridgeFind env v.induct | .error s!"{v.induct} is not an inductive type."
    return i.all.head!
  | .recInfo v => return v.all.head!
  | .quotInfo _ => return `Quot
  | _ => return n

def bridgeQuotients : List Name := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]

def bridgeStringConstants : Array Name := #[`String.ofList, `List.cons, `List.nil, `Char.ofNat, `Char]

/-- Open a goal even when the module's source is unavailable. Neither the
    expression nor its direct dependencies may come from the answer. In
    particular, do not call getUsedConstants on the entire declaration. -/
@[export leanlink_get_statement]
def getStatementExport (handle : UInt64) (constName : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let some ci := env.find? (WXF.nameOfString constName) |
    return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")
  let mut roots := ci.type.getUsedConstants
  if (ci.type.find? fun | .lit (.strVal _) => true | _ => false).isSome then
    roots := roots ++ bridgeStringConstants
  if (ci.type.find? fun | .lit (.natVal _) => true | _ => false).isSome then
    roots := roots.push ``Nat
  return WXF.serialize (WXF.wlAssociation #[
    (WXF.string "Kind", WXF.string (WXF.constantKind ci)),
    (WXF.string "Universes", WXF.wlList (ci.levelParams.toArray.map fun n => WXF.string n.toString)),
    (WXF.string "Constants", WXF.wlList (roots.map fun n => WXF.string n.toString)),
    (WXF.string "Type", WXF.exprToSharedWXF ci.type)])

/-- The constants a block, or a constant alone, declares, which its dependencies leave
    out, and its dependencies: what its members mention, the constants of a string
    literal if one occurs, each once, in order. -/
def bridgeDependencies (env : Environment) (primary : Name) : Except String (List Name × Array Name) := do
  let (members, own, stringMembers) ← match ← bridgeFind env primary with
    | .inductInfo _ =>
      let (types, constructors, recursors) ← bridgeBlock env primary
      pure (types ++ constructors, types ++ constructors ++ recursors, types ++ constructors)
    | .quotInfo _ => pure (bridgeQuotients, bridgeQuotients, [primary])
    | _ => pure ([primary], [primary], [primary])
  let mut dependencies : Array Name := #[]
  for m in members do
    dependencies := dependencies ++ bridgeUsed (← bridgeFind env m)
  let mut strings := false
  for m in stringMembers do
    strings := strings || bridgeHasString (← bridgeFind env m)
  if strings then dependencies := dependencies ++ bridgeStringConstants
  let mut seen : NameHashSet := {}
  let mut unique : Array Name := #[]
  for d in dependencies do
    if !seen.contains d then
      seen := seen.insert d
      unique := unique.push d
  return (own, unique)

/-- The cone of the roots in the order the TypeTheory bridge declares it: depth first,
    each block or constant after what it depends on, by its primary name, with each
    constant's kind and universe parameters, those of the blocks' members and recursors
    included. -/
partial def bridgeCone (env : Environment) (roots : Array Name) : Except String (Array Name × Array Name) := do
  let mut visited : NameHashSet := {}
  let mut stack : Array (Name × Bool) := roots.reverse.map (·, false)
  let mut order : Array Name := #[]
  let mut constants : Array Name := #[]
  while !stack.isEmpty do
    let (n, done) := stack.back!
    stack := stack.pop
    if done then
      order := order.push n
    else
      let primary ← bridgePrimary env n
      if !visited.contains primary then
        visited := visited.insert primary
        stack := stack.push (primary, true)
        let (own, dependencies) ← bridgeDependencies env primary
        constants := constants ++ own.toArray
        for d in (dependencies.filter fun d => !own.contains d).reverse do
          stack := stack.push (d, false)
  return (order, constants)

/-- An inductive type's information as the bridge's inductiveInformation reads it from the
    recursor: its parameters, its block's types, how many types are nested in them, the
    constructors of the block and its own. -/
def bridgeInductive (env : Environment) (n : Name) : Option ByteArray := do
  let .inductInfo v ← env.find? n | none
  let blockConstructors := v.all.flatMap fun t => match env.find? t with
    | some (.inductInfo tv) => tv.ctors
    | _ => []
  let names (ns : List Name) := WXF.wlList (ns.toArray.map fun c => WXF.string c.toString)
  some (WXF.wlList #[WXF.integer v.numParams, names v.all, WXF.integer v.numNested, names blockConstructors, names v.ctors])

/-- The TypeTheory bridge's cone of the roots, one per line (bridgeCone): <|"Order" ->
    {name, ...}, "Constants" -> <|name -> {kind, {level parameter, ...}}, ...|>,
    "Inductives" -> <|type -> {parameters, block, nested, block constructors, constructors}, ...|>|>. -/
@[export leanlink_get_bridge_cone]
def getBridgeConeExport (handle : UInt64) (rootNames : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let roots := ((rootNames.splitOn "\n").filter (· ≠ "")).toArray.map WXF.nameOfString
  match bridgeCone env roots with
  | .error message => return WXF.serialize (WXF.string s!"ERROR: {message}")
  | .ok (order, constants) =>
    let entries := constants.filterMap fun n => (env.find? n).map fun ci =>
      (WXF.string n.toString, WXF.wlList #[WXF.string (WXF.constantKind ci), WXF.wlList (ci.levelParams.toArray.map fun p => WXF.string p.toString)])
    let inductives := constants.filterMap fun n => (bridgeInductive env n).map fun info => (WXF.string n.toString, info)
    return WXF.serialize (WXF.wlAssociation #[
      (WXF.string "Order", WXF.wlList (order.map fun n => WXF.string n.toString)),
      (WXF.string "Constants", WXF.wlAssociation entries),
      (WXF.string "Inductives", WXF.wlAssociation inductives)
    ])

-- ============================================================================
-- Definition unfolding
-- ============================================================================

/-- Try to unfold the head of an application chain.
    Given `f a1 a2 ... an` where `f` is a const with a definition,
    replace `f` with its definition body and beta-reduce. -/
private def unfoldHead (env : Environment) (e : Expr) : Expr :=
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const name _ =>
    match env.find? name with
    | some ci =>
      match ci.value? true with -- allowOpaque := true: Lean 4.30 gates theorem/opaque proofs behind it
      | some v => (Lean.mkAppN v args).headBeta
      | none => e
    | none => e
  | _ => e

/-- Unfold constants in an expression by the given number of levels.
    Level 0 = no unfolding. Level 1 = unfold each definition once, etc. -/
partial def unfoldExpr (env : Environment) (e : Expr) (level : Nat) : Expr :=
  if level == 0 then e
  else
    let e' := unfoldHead env e
    if Expr.equal e' e then
      -- Head didn't unfold — recurse into subexpressions
      match e with
      | .forallE n t b bi =>
        .forallE n (unfoldExpr env t level) (unfoldExpr env b level) bi
      | .lam n t b bi =>
        .lam n (unfoldExpr env t level) (unfoldExpr env b level) bi
      | .app fn arg =>
        .app (unfoldExpr env fn level) (unfoldExpr env arg level)
      | .letE n t v b nd =>
        .letE n (unfoldExpr env t level) (unfoldExpr env v level) (unfoldExpr env b level) nd
      | .mdata md inner => .mdata md (unfoldExpr env inner level)
      | _ => e
    else
      -- Head was unfolded — recurse on the result with level-1
      unfoldExpr env e' (level - 1)

/-- Get type with definition unfolding. unfoldLevel controls how many rounds. -/
@[export leanlink_get_type_unfolded]
def getTypeUnfoldedExport (handle : UInt64) (constName : @& String)
    (unfoldLevel : UInt32) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let name := WXF.nameOfString constName
  match env.find? name with
  | some ci =>
    let ty := unfoldExpr env ci.type unfoldLevel.toNat
    return WXF.serialize (WXF.exprToWXF ty)
  | none => return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")

/-- Get value with definition unfolding. -/
@[export leanlink_get_value_unfolded]
def getValueUnfoldedExport (handle : UInt64) (constName : @& String)
    (unfoldLevel : UInt32) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let name := WXF.nameOfString constName
  match env.find? name with
  | some ci =>
    match ci.value? true with -- allowOpaque := true: Lean 4.30 gates theorem/opaque proofs behind it
    | some v =>
      let v' := unfoldExpr env v unfoldLevel.toNat
      return WXF.serialize (WXF.exprToWXF v')
    | none => return WXF.serialize (WXF.string s!"No value for: {constName}")
  | none => return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")

-- ============================================================================
-- Lean-native pretty-printing
-- ============================================================================

/-- Pretty-print an expression using Lean's built-in pretty-printer.
    Uses the environment's notations, so infix ops, implicit elision, etc. work. -/
def ppExprInEnv (env : Environment) (e : Expr) (opens : List Name := []) : IO String := do
  try
    let ctx : Core.Context := {
      fileName := "<pp>"
      fileMap := { source := "", positions := #[0] }
      -- names under these namespaces print unqualified, as after `open`
      openDecls := opens.map fun ns => OpenDecl.simple ns []
    }
    let st : Core.State := { env }
    let res ←
      ((Meta.MetaM.run' (do
        let fmt ← PrettyPrinter.ppExpr e
        return s!"{fmt}") : CoreM String).run ctx st).toIO'
    match res with
    | .ok (s, _) => return s
    | .error _ => return s!"{e.dbgToString}"
  catch _ =>
    return s!"{e.dbgToString}"

/-- Comma-separated namespaces (as sent from WL) to the list `ppExprInEnv` opens. -/
def parseOpens (opens : String) : List Name :=
  (opens.splitOn ",").filterMap fun ns =>
    let ns := ns.trimAscii.toString
    if ns.isEmpty then none else some ns.toName

/-- Get pretty-printed type string. Optionally unfolds N levels first. -/
@[export leanlink_pp_type]
def ppTypeExport (handle : UInt64) (constName : @& String)
    (unfoldLevel : UInt32) (opens : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let name := WXF.nameOfString constName
  match env.find? name with
  | some ci =>
    let ty := if unfoldLevel.toNat > 0
      then unfoldExpr env ci.type unfoldLevel.toNat
      else ci.type
    let s ← ppExprInEnv env ty (parseOpens opens)
    return WXF.serialize (WXF.string s)
  | none => return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")

/-- Get pretty-printed value/proof string. Optionally unfolds N levels first. -/
@[export leanlink_pp_value]
def ppValueExport (handle : UInt64) (constName : @& String)
    (unfoldLevel : UInt32) (opens : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let name := WXF.nameOfString constName
  match env.find? name with
  | some ci =>
    match ci.value? true with -- allowOpaque := true: Lean 4.30 gates theorem/opaque proofs behind it
    | some v =>
      let v' := if unfoldLevel.toNat > 0
        then unfoldExpr env v unfoldLevel.toNat
        else v
      let s ← ppExprInEnv env v' (parseOpens opens)
      return WXF.serialize (WXF.string s)
    | none => return WXF.serialize (WXF.string s!"No value for: {constName}")
  | none => return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")

/-- Pretty-print an arbitrary WXF-encoded expression using Lean's formatter.
    Returns WXF string with the formatted output. -/
@[export leanlink_pp_expr]
def ppExprExport (handle : UInt64) (exprWXF : @& ByteArray) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  match WXF.deserializeExpr exprWXF with
  | none => return WXF.serialize (WXF.string "ERROR: failed to deserialize expression")
  | some expr =>
    let s ← ppExprInEnv env expr
    return WXF.serialize (WXF.string s)


/-- Type-check a WXF-encoded expression against an environment.
    Returns WXF with both the inferred type (as expr tree) and pretty-printed string. -/
@[export leanlink_type_check]
def typeCheckExport (handle : UInt64) (exprWXF : @& ByteArray) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  -- Deserialize WXF to Lean.Expr
  match WXF.deserializeExpr exprWXF with
  | none => return WXF.serialize (WXF.string "ERROR: failed to deserialize expression")
  | some expr =>
    -- Type-check in MetaM
    let ctx : Core.Context := {
      fileName := "<typecheck>"
      -- inferring a type does not run tactics, and in a session that has done much work a heartbeat limit
      -- counted from the start of the process could stop it
      maxHeartbeats := 0
      fileMap := { source := "", positions := #[0] }
    }
    let st : Core.State := { env }
    try
      let res ←
        ((Meta.MetaM.run' (do
          let ty ← Meta.inferType expr
          -- printing can fail where checking does not, as for the type of Fin.isLt; the type is still returned
          let ppStr ← try
              let fmt ← PrettyPrinter.ppExpr ty
              pure s!"{fmt}"
            catch _ => pure s!"{ty}"
          return (ty, ppStr)) : CoreM (Expr × String)).run ctx st).toIO'
      match res with
      | .ok ((ty, ppStr), _) =>
        -- Return association with both expr tree and string
        let tyWXF := WXF.exprToWXF ty
        let ppWXF := WXF.string ppStr
        return WXF.serialize (WXF.wlAssociation #[
          (WXF.string "Type", tyWXF),
          (WXF.string "TypeForm", ppWXF)])
      | .error e => return WXF.serialize (WXF.string s!"ERROR: type check failed: {← e.toMessageData.toString}")
    catch e =>
      return WXF.serialize (WXF.string s!"ERROR: type check exception: {e}")

/-- Get full constant info as WXF. -/
@[export leanlink_get_constant]
def getConstantExport (handle : UInt64) (constName : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let name := WXF.nameOfString constName
  match env.find? name with
  | some ci => return WXF.serialize (WXF.constantToWXF ci)
  | none => return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")

/-- Axioms a constant transitively depends on, via Lean.collectAxioms: the same
    traversal as `#print axioms`, following every auxiliary declaration (the
    omega/simp/decide `_proof_N` / `_auxLemma` lemmas a display graph filters out).
    Returns a WXF list of names, sorted. -/
@[export leanlink_collect_axioms]
def collectAxiomsExport (handle : UInt64) (constName : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let name := WXF.nameOfString constName
  unless env.contains name do
    return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")
  let ctx : Core.Context := {
    fileName := "<axioms>"
    fileMap := { source := "", positions := #[0] }
  }
  let st : Core.State := { env }
  try
    let res ← ((Lean.collectAxioms name : CoreM (Array Name)).run ctx st).toIO'
    match res with
    | .ok (axioms, _) =>
      let names := (axioms.map toString).qsort (fun a b => a < b)
      return WXF.serialize (WXF.wlList (names.map WXF.string))
    | .error _ => return WXF.serialize (WXF.string "ERROR: collectAxioms failed")
  catch _ =>
    return WXF.serialize (WXF.string "ERROR: collectAxioms exception")

/-- The constants a module declares, with their kinds, read from the module's
    own olean data: exactly what it defines, however it was written - inside a
    namespace, through a macro, `private`, or with attributes. -/
@[export leanlink_module_constant_kinds]
def moduleConstantKindsExport (handle : UInt64) (moduleStr : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let some idx := env.getModuleIdx? moduleStr.toName
    | return WXF.serialize (WXF.string s!"ERROR: module not loaded: {moduleStr}")
  let some data := env.header.moduleData[idx.toNat]?
    | return WXF.serialize (WXF.string s!"ERROR: no module data for {moduleStr}")
  let entries := data.constNames.filterMap fun name =>
    (env.find? name).map fun ci => (WXF.string name.toString, WXF.string (WXF.constantKind ci))
  return WXF.serialize (WXF.wlAssociation entries)

/-- Replay the module that declares a constant through the kernel, as `leanchecker`
    does: import the module's own imports, then add every constant the module declares
    to that environment, each one checked by the kernel. A declaration that never
    passed the kernel (`set_option debug.skipKernelTC`, a direct `addDecl`) fails here,
    while the module's stored data, which `collectAxioms` reads, cannot show it. The
    constants come from the module data as loaded, so a module compiled to a temporary
    file is checked too. Gives the module and its number of constants, or "REJECTED: "
    with the kernel's message, or "ERROR: " when the check itself cannot run. -/
@[export leanlink_kernel_check]
def kernelCheckExport (handle : UInt64) (constName : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let name := WXF.nameOfString constName
  let some idx := env.getModuleIdxFor? name
    | return WXF.serialize (WXF.string s!"ERROR: {constName} is not from an imported module")
  let some data := env.header.moduleData[idx.toNat]?
    | return WXF.serialize (WXF.string s!"ERROR: no module data for {constName}")
  let some module := env.allImportedModuleNames[idx.toNat]?
    | return WXF.serialize (WXF.string s!"ERROR: no module at index {idx.toNat}")
  if let some searchPath := (← searchPathStore.get)[handle]? then
    Lean.searchPathRef.set searchPath
  -- the module's imports, from the state that reading the module itself left: nothing is read again
  let base ← match (← (withImporting do finalizeImport (← importState data.imports) data.imports {} 0 (leakEnv := false) (loadExts := false)).toBaseIO) with
    | .ok base => pure base
    | .error e => return WXF.serialize (WXF.string s!"ERROR: cannot import the imports of {module}: {e}")
  -- constNames is constants.map (·.name); iterating constants alone also keeps the
  -- compiled code off Array.toSubarray, which the Windows libleanshared does not export
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for ci in data.constants do
    newConstants := newConstants.insert ci.name ci
  match (← (base.replay newConstants).toBaseIO) with
  | .ok _ =>
    return WXF.serialize (WXF.wlAssociation #[
      (WXF.string "Module", WXF.string module.toString),
      (WXF.string "Declarations", WXF.integer newConstants.size)])
  | .error e => return WXF.serialize (WXF.string s!"REJECTED: {e}")

/-- The module that declares a constant. -/
@[export leanlink_constant_module]
def constantModuleExport (handle : UInt64) (constName : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let name := WXF.nameOfString constName
  unless env.contains name do
    return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")
  let some idx := env.getModuleIdxFor? name
    | return WXF.serialize (WXF.string s!"ERROR: {constName} is not from an imported module")
  match env.allImportedModuleNames[idx.toNat]? with
  | some m => return WXF.serialize (WXF.string m.toString)
  | none => return WXF.serialize (WXF.string s!"ERROR: no module at index {idx.toNat}")

/-- Where a constant is declared in its source file: the declaration's range
    (1-based lines, 0-based codepoint columns) from the olean's declaration-range
    data, as recorded at elaboration. -/
@[export leanlink_decl_range]
def declRangeExport (handle : UInt64) (constName : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let name := WXF.nameOfString constName
  unless env.contains name do
    return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")
  let ctx : Core.Context := {
    fileName := "<declrange>"
    fileMap := { source := "", positions := #[0] }
  }
  let st : Core.State := { env }
  try
    let res ← ((Lean.findDeclarationRanges? name : CoreM (Option DeclarationRanges)).run ctx st).toIO'
    match res with
    | .ok (some r, _) =>
      return WXF.serialize (WXF.wlAssociation #[
        (WXF.string "StartLine", WXF.integer r.range.pos.line),
        (WXF.string "StartColumn", WXF.integer r.range.pos.column),
        (WXF.string "EndLine", WXF.integer r.range.endPos.line),
        (WXF.string "EndColumn", WXF.integer r.range.endPos.column)])
    | .ok (none, _) => return WXF.serialize (WXF.string s!"ERROR: no declaration range for {constName}")
    | .error _ => return WXF.serialize (WXF.string "ERROR: findDeclarationRanges? failed")
  catch _ =>
    return WXF.serialize (WXF.string "ERROR: findDeclarationRanges? exception")

/-- Get used constants from a constant's type and value expressions.
    Returns WXF-encoded Association: <|"type" -> {names...}, "value" -> {names...}|> -/
@[export leanlink_get_used_constants]
def getUsedConstantsExport (handle : UInt64) (constName : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let name := WXF.nameOfString constName
  match env.find? name with
  | some ci =>
    let typeNames := ci.type.getUsedConstants
    let typeConsts := typeNames.map fun n => WXF.string n.toString
    let valueNames := match ci.value? true with -- allowOpaque := true: Lean 4.30 gates theorem/opaque proofs behind it
      | some v => v.getUsedConstants
      | none => #[]
    let valueConsts := valueNames.map fun n => WXF.string n.toString
    -- Also include structural refs (e.g. inductive→constructor) via getUsedConstantsAsSet
    let allUsed := ci.getUsedConstantsAsSet
    let typeSet : Lean.NameHashSet := typeNames.foldl (fun s n => s.insert n) {}
    let valueSet : Lean.NameHashSet := valueNames.foldl (fun s n => s.insert n) {}
    let structConsts := allUsed.toArray.foldl (init := #[]) fun acc n =>
      if typeSet.contains n || valueSet.contains n then acc
      else acc.push (WXF.string n.toString)
    -- whether a string literal occurs, which the kernel reads as String.ofList of its characters
    let hasString (e : Expr) : Bool := (e.find? fun | .lit (.strVal _) => true | _ => false).isSome
    let strings := hasString ci.type || (ci.value? true).any hasString
    let result := WXF.wlAssociation #[
      (WXF.string "type", WXF.wlList typeConsts),
      (WXF.string "value", WXF.wlList (valueConsts ++ structConsts)),
      (WXF.string "stringLiterals", WXF.symbol (if strings then "True" else "False")),
      -- in the order the constant declares them, which a universe parameter that does not occur in the type
      -- has as well
      (WXF.string "levelParams", WXF.wlList (ci.levelParams.toArray.map fun n => WXF.string n.toString))
    ]
    return WXF.serialize result
  | none => return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")

-- ============================================================================
-- Phase 3: Proof state store for interactive tactics
-- ============================================================================

/-- Serialize a single goal to WXF -/
def goalToWXF (env : Environment) (mstate : Meta.State) (goalId : MVarId) : IO ByteArray := do
  let ctx : Core.Context := {
    fileName := "<tactic>"
    fileMap := { source := "", positions := #[0] }
  }
  let st : Core.State := { env }
  let res ←
    ((goalId.withContext do
      let target ← instantiateMVars (← goalId.getType)
      let targetPP ← PrettyPrinter.ppExpr target
      let lctx ← getLCtx
      let mut ctxEntries : Array ByteArray := #[]
      for ldecl in lctx do
        unless ldecl.isImplementationDetail do
          let tyPP ← PrettyPrinter.ppExpr ldecl.type
          ctxEntries := ctxEntries.push (WXF.wlAssociation #[
            (WXF.string "name", WXF.string ldecl.userName.toString),
            (WXF.string "type", WXF.string s!"{tyPP}"),
            (WXF.string "typeExpr", WXF.exprToWXF ldecl.type)])
      -- Match the tag Lean's case selector compares, without hygiene markers.
      let tag := (← goalId.getTag).eraseMacroScopes
      return WXF.wlAssociation #[
        (WXF.string "case", if tag.isAnonymous then WXF.symbol "None" else WXF.string tag.toString),
        (WXF.string "target", WXF.string s!"{targetPP}"),
        (WXF.string "targetExpr", WXF.exprToWXF target),
        (WXF.string "context", WXF.wlList ctxEntries)]
    : MetaM ByteArray).run' (s := mstate) |>.run ctx st).toIO'
  match res with
  | .ok (ba, _) => return ba
  | .error _ => return WXF.string "ERROR: failed to serialize goal"

/-- Open a proof goal for a named constant's type. -/
@[export leanlink_open_goal]
def openGoalExport (handle : UInt64) (constName : @& String) : IO ByteArray := do
  let store ← envStore.get
  let some env := store[handle]? | return WXF.serialize (WXF.string "ERROR: invalid handle")
  let name := WXF.nameOfString constName
  let some ci := env.find? name
    | return WXF.serialize (WXF.string s!"ERROR: constant not found: {constName}")
  let ctx : Core.Context := {
    fileName := "<tactic>"
    fileMap := { source := "", positions := #[0] }
  }
  let st : Core.State := { env }
  let res ←
    ((do
      -- Start with the same anonymous tag as a theorem's outer by block.
      -- A display name here would also prefix every subsequent case.
      let goalMVar ← Meta.mkFreshExprMVar (some ci.type) .syntheticOpaque
      let goalId := goalMVar.mvarId!
      let mstate ← getThe Meta.State
      return (goalId, mstate)
    : MetaM (MVarId × Meta.State)).run' |>.run ctx st).toIO'
  match res with
  | .error _ => return WXF.serialize (WXF.string "ERROR: failed to create goal")
  | .ok ((goalId, mstate), coreState') =>
    let proofId ← nextProofId.get
    nextProofId.set (proofId + 1)
    let ps : ProofState := {
      handle, theoremName := name, root := goalId, type := ci.type, levels := ci.levelParams
      env := env
      metaState := mstate
      coreState := coreState'
      goals := [goalId]
    }
    proofStore.modify (·.insert proofId ps)
    let goalWXF ← goalToWXF env mstate goalId
    return WXF.serialize (WXF.wlAssociation #[
      (WXF.string "stateId", WXF.integer proofId.toNat),
      (WXF.string "goals", WXF.wlList #[goalWXF]),
      (WXF.string "goalCount", WXF.integer 1)])

-- Native computation is an assumption even if the answer is small. Only
-- retain the closed Boolean equality generated for the current command.
-- The caller imports its real axiom, with dependencies, into TypeTheory.
def nativeAssumption (decl : Name) (info : ConstantInfo) : Bool := Id.run do
  let .axiomInfo ax := info | return false
  let .str p suffix := privateToUserName ax.name | return false
  unless (p == decl ++ `_native.native_decide || p == decl ++ `_native.bv_decide ||
      p == decl ++ `_native.decide) && suffix.startsWith "ax_" do return false
  return !ax.isUnsafe && ax.type.isAppOfArity ``Eq 3 &&
    ax.type.appFn!.appFn!.appArg!.isConstOf ``Bool && ax.type.appArg!.isConstOf ``Bool.true &&
    !ax.type.hasFVar && !ax.type.hasMVar && !ax.type.hasSorry

private def basicStep (ps : ProofState) (tacticStr : String) : MetaM (List MVarId) := do
  let tacticParts := tacticStr.trimAscii.toString.splitOn " " |>.filter (· ≠ "")
  let tacticName := tacticParts.head!
  -- Strip parentheses from args (tacticSource may wrap apps in parens)
  let stripParens (s : String) : String :=
    s.replace "(" "" |>.replace ")" ""
  let tacticArgs := tacticParts.tail!.map stripParens |>.filter (· ≠ "")
  -- Run the tactic via MetaM
  let goalId := ps.goals.head!
  goalId.withContext do
    let newGoals : List MVarId ← match tacticName with
      | "intro" =>
        if tacticArgs.isEmpty then
          let (_, g) ← goalId.intro1
          pure [g]
        else
          let mut g := goalId
          for name in tacticArgs do
            let (_, g') ← g.intro name.toName
            g := g'
          pure [g]
      | "intros" =>
        let (_, g) ← goalId.intros
        pure [g]
      | "exact" =>
        -- Resolve each token (hypothesis or constant), fold into application
        let resolveToken (tok : String) : MetaM Expr := do
          let name := tok.toName
          let lctx ← getLCtx
          match lctx.findFromUserName? name with
          | some ldecl => pure ldecl.toExpr
          | none =>
            -- Fresh universe metavariables, so a universe-polymorphic lemma
            -- can unify with the goal in the type check below.
            if ps.env.contains name then Meta.mkConstWithFreshMVarLevels name
            else throwError s!"unknown term: {tok}"
        if tacticArgs.isEmpty then throwError "exact requires an argument"
        let head ← resolveToken tacticArgs.head!
        let mut term := head
        for arg in tacticArgs.tail! do
          let argExpr ← resolveToken arg
          term := Lean.mkApp term argExpr
        -- mkApp builds the application unchecked and MVarId.assign is the raw
        -- assignment, so without this any term closed any goal (exact Nat.zero
        -- "proved" False). Type-check the term, then require its type to be
        -- definitionally equal to the goal before assigning.
        Meta.check term
        let termType ← Meta.inferType term
        let goalType ← goalId.getType
        unless (← Meta.isDefEq termType goalType) do
          throwError m!"exact: type mismatch{indentExpr term}\nhas type{indentExpr termType}\nbut the goal is{indentExpr goalType}"
        goalId.assign term
        pure []
      | "apply" =>
        let termStr := " ".intercalate tacticArgs
        let name := termStr.toName
        let lctx ← getLCtx
        let e ← match lctx.findFromUserName? name with
          | some ldecl => pure ldecl.toExpr
          | none =>
            match ps.env.find? name with
            | some ci => pure (Lean.mkConst name (ci.levelParams.map Level.param))
            | none => throwError s!"unknown identifier: {termStr}"
        goalId.apply e
      | "assumption" =>
        goalId.assumption
        pure []
      | "rfl" =>
        goalId.refl
        pure []
      | "constructor" =>
        -- Manual constructor: find target inductive, apply first ctor
        let target ← goalId.getType
        let target ← Meta.whnf target
        let fn := Expr.getAppFn target
        let some indName := fn.constName?
          | throwError "constructor: target is not an inductive application"
        let some (.inductInfo val) := ps.env.find? indName
          | throwError s!"constructor: {indName} is not an inductive type"
        if val.ctors.isEmpty then throwError s!"constructor: {indName} has no constructors"
        let ctorName := val.ctors.head!
        let ctorExpr := Lean.mkConst ctorName (val.levelParams.map Level.param)
        goalId.apply ctorExpr
      | "trivial" =>
        try goalId.refl; pure []
        catch _ => do goalId.assumption; pure []
      | _ => throwError s!"unsupported tactic: {tacticName}"
    return newGoals ++ ps.goals.tail!

-- MutualClosure assigns the placeholder of a lifted let-rec before Lean
-- computes its universe parameters. The declaration compiler fixes its
-- own expressions later. A saved goal also needs the same parameters.
def finishLocalLevels (names : Std.HashMap Name (List Level)) (term : Expr) : Expr :=
  if names.isEmpty then term else term.replace fun
    | .const n [] => names[n]?.map (mkConst n ·)
    | _ => none

/-- In a declaration Lean lifts local recursive functions after elaborating
    the body. An interactive step has no enclosing declaration. Run this
    part of the declaration elaborator on the local definitions alone,
    preserving the actual closures assigned to the tactic's metavariables. -/
def finishTacticLocals (goals : List MVarId) : Elab.Term.TermElabM Unit := do
  let pending ← Elab.Term.getLetRecsToLift
  if pending.isEmpty then return
  let defs ← Elab.Term.MutualClosure.main #[] #[] #[] #[] pending
  let defs ← Elab.levelMVarToParamTypesPreDecls defs
  let defs ← Elab.instantiateMVarsAtPreDecls defs
  let defs ← Elab.fixLevelParams defs (← Elab.Term.getLevelNames) []
  let defs := defs.map fun d =>
    { d with modifiers := { d.modifiers with computeKind := .noncomputable } }
  Elab.addPreDefinitions ({}, #[]) defs
  let mut levels : Std.HashMap Name (List Level) := {}
  for d in defs do
    if !d.levelParams.isEmpty then
      levels := levels.insert d.declName (d.levelParams.map mkLevelParam)
  for localFn in pending do
    let id := localFn.mvarId
    let some value ← getExprMVarAssignment? id | throwError "missing local function {localFn.declName}"
    let value := finishLocalLevels levels value
    modifyMCtx fun m => { m with eAssignment := m.eAssignment.insert id value }
    for g in goals do
      g.modifyDecl fun d =>
        if d.lctx.contains localFn.fvarId then
          { d with lctx := d.lctx.setKind localFn.fvarId .default }
        else d

-- Use the same tactic category and elaborators as a Lean by block.
-- The old state stays usable on both success and failure.
private def evaluateStep (ps : ProofState) (decl : Name) (text : String) (syntax? : Option Syntax) :
    Elab.Term.TermElabM (List MVarId × Meta.State × Array Name) :=
  Elab.Term.withDeclName decl <| Elab.Term.withoutErrToSorry <| Elab.Term.withLevelNames ps.levels do
    let goals ← match syntax? with
      | none => basicStep ps text
      | some stx => do
        let goals ← Elab.Tactic.run ps.goals.head! do
          Elab.Tactic.setGoals ps.goals
          Elab.Tactic.evalTactic stx[1]
        Elab.Term.synthesizeSyntheticMVarsNoPostponing
        finishTacticLocals goals
        goals.filterM fun g => return !(← g.isAssigned)
    if goals.eraseDups.length != goals.length then throwError "duplicated goal"
    let value ← instantiateMVars (mkMVar ps.root)
    if value.hasSorry then throwError "an admission is not a proof"
    -- An extension can add declarations while leaving goals for the next
    -- tactic. Audit the new declarations now, before they enter that state.
    for (name, info) in (← getEnv).constants.map₂.toList do
      if ps.env.contains name then continue
      if (info matches .axiomInfo _) && !nativeAssumption decl info then
        throwError "unexpected axiom {name}"
    if !goals.isEmpty then
      Meta.check value
      unless ← Meta.isDefEq (← Meta.inferType value) ps.type do
        throwError "tactic changed the type of the original goal"
    let mut axioms := #[]
    if goals.isEmpty then
      if value.hasFVar || value.hasMVar then throwError "incomplete assignment"
      -- Check under the original type, even for an elaborator that
      -- assigned a metavariable directly or silently discarded a goal.
      let name ← mkAuxDeclName `proof
      axioms ← withoutModifyingEnv do
        if ← Meta.isProp ps.type then
          addDecl (.thmDecl {name, type := ps.type, levelParams := ps.levels, value})
        else
          addDecl (.defnDecl {name, type := ps.type, levelParams := ps.levels, value, hints := .abbrev, safety := .safe})
        let used ← collectAxioms name
        if used.contains ``sorryAx then throwError "the proof depends on sorryAx"
        for c in used do
          if ps.env.contains c then continue
          let some info := (← getEnv).find? c | throwError "unknown axiom {c}"
          if !nativeAssumption decl info then throwError "unexpected axiom {c}"
        pure used
    return (goals, ← getThe Meta.State, axioms)

private def stepError (msg : String) : ByteArray :=
  WXF.serialize (WXF.string ("ERROR: tactic failed: " ++ msg))

private def runStateStep (ps : ProofState) (stateId : UInt64) (text : String) : IO ByteArray := do
  let source := "by\n  " ++ text.replace "\n" "\n  " ++ "\n"
  let env := ps.env.setMainModule `LeanLinkState
  let ctx : Core.Context := {
    fileName := "<tactic>", fileMap := FileMap.ofString source
    options := Elab.async.set {} false
  }
  let syntax? ← if (← withoutExtensions.get).contains ps.handle then pure none else do
    match Parser.runParserCategory env `term source "<tactic>" with
    | .ok stx =>
      unless stx.isOfKind `Lean.Parser.Term.byTactic do
        return stepError "expected a tactic sequence"
      pure (some stx)
    | .error msg => return stepError msg
  let decl := Name.str `LeanLinkState ("step" ++ toString stateId)
  let next := evaluateStep ps decl text syntax?
  let st := { ps.coreState with env, messages := {}, traceState := {}, snapshotTasks := #[] }
  let res ← ((next.run' |>.run' (s := ps.metaState)).run ctx st).toIO'
  match res with
  | .error e => return stepError (← e.toMessageData.toString)
  | .ok ((goals, metaState, axioms), coreState) =>
    if coreState.messages.hasErrors then
      let errors := coreState.messages.toList.filter (·.severity == .error)
      return stepError ("\n".intercalate (← errors.mapM (·.data.toString)))
    let newId ← nextProofId.get
    let nextState := { ps with
      parent := stateId, command := text, axioms, env := coreState.env, metaState, coreState, goals }
    let goalWXFs ← goals.toArray.mapM (goalToWXF coreState.env metaState)
    nextProofId.set (newId + 1)
    proofStore.modify (·.insert newId nextState)
    return WXF.serialize (WXF.wlAssociation #[
      (WXF.string "stateId", WXF.integer newId.toNat),
      (WXF.string "goals", WXF.wlList goalWXFs),
      (WXF.string "axioms", WXF.wlList (axioms.map (fun n => WXF.string n.toString))),
      (WXF.string "goalCount", WXF.integer goals.length)])

/-- Apply a tactic in the environment and import path of the original goal. -/
@[export leanlink_apply_tactic]
def applyTacticExport (stateId : UInt64) (tacticStr : @& String) : IO ByteArray := do
  let some ps := (← proofStore.get)[stateId]? | return stepError "invalid or released proof state"
  if ps.goals.isEmpty then return stepError "no goals to solve"
  if tacticStr.trimAscii.isEmpty then return stepError "expected a tactic"
  let saved ← Lean.searchPathRef.get
  try
    if let some path := (← searchPathStore.get)[ps.handle]? then Lean.searchPathRef.set path
    runStateStep ps stateId tacticStr
  catch error =>
    return stepError error.toString
  finally
    Lean.searchPathRef.set saved

end LeanLink
