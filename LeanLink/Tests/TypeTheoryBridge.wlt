(* TypeTheoryBridge.wlt -- LeanToTypeTheory and TypeTheoryToLean, the bridge to WolframInstitute/TypeTheory *)

(* Requires: Wolfram`LeanLink` and WolframInstitute/TypeTheory, as run_tests.wls sets up *)

BeginTestSection["TypeTheoryBridge"]

Needs["WolframInstitute`TypeTheory`"]

$lean = LeanImportString["theorem bridgeProbe (n : Nat) : 0 + n = n := Nat.zero_add n"]

(* ================================================================ *)
(* From Lean                                                         *)
(* ================================================================ *)

(* the table of shared subterms of a constant's type or value decodes to the term the full export writes out *)
sharedExportSameQ[handle_, name_String, field_String] := SameQ[
    Wolfram`LeanLink`Private`sharedExpression[Wolfram`LeanLink`Private`decodeWXF[If[field === "Type", Wolfram`LeanLink`Private`$getTypeSharedFn, Wolfram`LeanLink`Private`$getValueSharedFn][handle, name]]],
    Wolfram`LeanLink`Private`decodeWXF[If[field === "Type", Wolfram`LeanLink`Private`$getTypeFn, Wolfram`LeanLink`Private`$getValueFn][handle, name, 1000000]]
]

(* each subterm Lean shares sent once, as the bridge reads terms: the table decodes to the very term the
   full export writes out *)
VerificationTest[
    With[{handle = Wolfram`LeanLink`Private`extractHandle[$lean]},
        Function[{name, field}, sharedExportSameQ[handle, name, field]] @@@ {{"Nat.zero_add", "Type"}, {"Nat.zero_add", "Term"}, {"bridgeProbe", "Term"}, {"List.foldl", "Term"}, {"Nat.rec", "Type"}}
    ]
    ,
    {True, True, True, True, True}
    ,
    TestID -> "Shared-export-is-the-full-term"
]

VerificationTest[Keys[LeanToTypeTheory[$lean, "Eq.symm"]], {"Eq", "Eq.refl", InductiveRecursor["Eq"], "rfl", "Eq.symm"}, TestID -> "LeanToTypeTheory-Eq-symm-cone"]

(* The same universe can occur in many argument lists. Empty lists,
   repetitions and the order of the arguments must all survive gathering. *)
VerificationTest[
    With[
        {
            levels = {LeanLevelZero[], LeanLevelSucc[LeanLevelZero[]], LeanLevelParam["u"], LeanLevelMax[LeanLevelParam["u"], LeanLevelSucc[LeanLevelZero[]]]},
            ids = {{}, {3, 1, 3}, {4}, {}, {1, 4}, {3, 1, 3}, {}}
        },
        {
            Wolfram`LeanLink`Private`tableCoreLevelLists[levels, ids] === Map[Wolfram`LeanLink`Private`coreLevel, Function[list, levels[[list]]] /@ ids, {2}],
            Wolfram`LeanLink`Private`tableCoreLevelLists[{}, {{}, {}}],
            Wolfram`LeanLink`Private`tableCoreLevelLists[{}, {}]
        }
    ]
    ,
    {True, {{}, {}}, {}}
    ,
    TestID -> "LeanToTypeTheory-gathers-repeated-levels-with-empty-lists-and-original-order"
]

(* The nodes are in dependency order. A literal follows an application at a
   greater depth, and the next depth contains all five compound node kinds. *)
VerificationTest[
    Block[{
        Wolfram`LeanLink`Private`$kinds = <|"T" -> "axiom", "S" -> "inductive"|>, Wolfram`LeanLink`Private`$fieldSeed,
        table, fields, seed, terms, x = LeanBVar[0], type = LeanConst["T", {}]
    },
        table = <|
            "Names" -> {"x", "T", "S"}, "Naturals" -> {7}, "Strings" -> {}, "Levels" -> {}, "LevelLists" -> {{}},
            "Depths" -> {0, 0, 1, 0, 1, 1, 1, 1, 2}, "Roots" -> {{2, 5}, {6, 7}, {8, 9}, {3, 0}},
            "Nodes" -> {
                {0, 0, 0, 0, 0}, {2, 2, 1, 0, 0}, {3, 2, 1, 0, 0}, {7, 1, 0, 0, 0},
                {4, 1, 2, 1, 0}, {5, 1, 2, 1, 1}, {6, 1, 2, 4, 1}, {9, 3, 1, 1, 0}, {3, 3, 8, 0, 0}
            }
        |>;
        fields = Wolfram`LeanLink`Private`tableFields[{"a", "b", "c", "d"}, table];
        seed = Wolfram`LeanLink`Private`$fieldSeed;
        terms = Wolfram`LeanLink`Private`leanCore /@ {
            x, type, LeanLitNat[7], LeanApp[type, x], LeanLam["x", type, x, "default"], LeanForall["x", type, x, "implicit"],
            LeanLet["x", type, LeanLitNat[7], x], LeanProj["S", 1, x], LeanApp[LeanApp[type, x], LeanProj["S", 1, x]]
        };
        {
            seed["Terms"] === terms,
            (Values /@ Values[fields]) === {terms[[{2, 5}]], terms[[{6, 7}]], terms[[{8, 9}]], {terms[[4]], None}},
            seed["Starts"], seed["Roots"], seed["Codes"], Drop[seed["Parts"], 3]
        }
    ]
    ,
    {True, True, {0, 3, 8, 9}, {2, 4, 5, 6, 7, 8, 9}, {0, 0, 0, 4, 5, 6, 7, 9, 4}, {{2, 1, 0}, {2, 1, 0}, {2, 1, 0}, {2, 3, 1}, {1, 0, 0}, {4, 8, 0}}}
    ,
    TestID -> "LeanToTypeTheory-mixed-kinds-preserve-core-terms-seed-columns-and-root-order"
]

(* Match the core types before the general definitional equality check.
   Only ordinary binder names and the specified level parameters can vary. *)
VerificationTest[
    With[{
        forall = Wolfram`LeanLink`Private`coreHead["dependentFunctionType"],
        lambda = Wolfram`LeanLink`Private`coreHead["lambdaAbstraction"],
        app = Wolfram`LeanLink`Private`coreHead["application"],
        let = Wolfram`LeanLink`Private`coreHead["localDefinition"],
        ref = Wolfram`LeanLink`Private`coreHead["constantReference"],
        sort = Wolfram`LeanLink`Private`coreHead["universeSort"],
        level = Wolfram`LeanLink`Private`coreHead["levelParameter"],
        var = Wolfram`LeanLink`Private`coreHead["boundVariable"],
        nat = Wolfram`LeanLink`Private`coreHead["naturalLiteral"],
        proj = Wolfram`LeanLink`Private`coreHead["projection"]
    },
        Module[{env = TypeTheoryEnvironment[], u = level[HoldComplete["u"]], v = level[HoldComplete["v"]], same, left, right, shared},
            same[a_, b_] := Wolfram`LeanLink`Private`comparableEqualQ[env, a, b, {u -> v}];
            left = forall[HoldComplete["x"], sort[u], app[ref[HoldComplete["C"], {u}], var[0]], "Implicit"];
            right = forall[HoldComplete["y"], sort[v], app[ref[HoldComplete["C"], {v}], var[0]], "Explicit"];
            shared[t_] := Nest[Function[node, app[node, node]], t, 24];
            {
                same[left, right],
                same[shared[left], shared[right]],
                same[app[left, left], app[right, ReplacePart[right, 1 -> HoldComplete["z"]]]],
                same[left, ReplacePart[right, 0 -> lambda]],
                same[left, ReplacePart[right, 2 -> sort[u]]],
                same[left, ReplacePart[right, {3, 1} -> ref[HoldComplete["D"], {v}]]],
                same[left, ReplacePart[right, {3, 1} -> ref[HoldComplete["C"], {u}]]],
                same[left, ReplacePart[right, {3, 2} -> var[1]]],
                same[ReplacePart[left, 4 -> {"Explicit", 1}], ReplacePart[right, 4 -> {"Explicit", 0}]],
                same[proj[HoldComplete["S"], 0, left], proj[HoldComplete["S"], 1, right]],
                same[proj[HoldComplete["S"], 0, left], proj[HoldComplete["T"], 0, right]],
                same[let[HoldComplete["a"], sort[u], nat[1], var[0]], let[HoldComplete["b"], sort[v], nat[2], var[0]]],
                same[app[left, left], app[right, var[0]]]
            }
        ]
    ]
    ,
    {True, True, True, False, False, False, False, False, False, False, False, False, False}
    ,
    TestID -> "Recursor-comparison-checks-matching-and-mismatching-shared-types"
]

VerificationTest[
    With[{
        env = LeanToTypeTheory[$lean, {"outParam", "optParam"}],
        app = Wolfram`LeanLink`Private`coreHead["application"],
        ref = Wolfram`LeanLink`Private`coreHead["constantReference"],
        var = Wolfram`LeanLink`Private`coreHead["boundVariable"]
    },
        With[{out = app[ref[HoldComplete["outParam"], {}], var[0]], opt = app[app[ref[HoldComplete["optParam"], {}], var[0]], var[1]]},
            {
                Wolfram`LeanLink`Private`comparableEqualQ[env, out, var[0], {}],
                Wolfram`LeanLink`Private`comparableEqualQ[env, var[0], opt, {}],
                Wolfram`LeanLink`Private`comparableEqualQ[env, opt, var[1], {}],
                Wolfram`LeanLink`Private`comparableEqualQ[TypeTheoryEnvironment[], out, var[0], {}]
            }
        ]
    ]
    ,
    {True, True, False, False}
    ,
    TestID -> "Recursor-comparison-erases-only-verified-parameter-annotations"
]

(* the shim walks the cone in Lean, in the order coneOrder gives, with the kinds, universe parameters and inductive types'
   information the bridge would otherwise read *)
VerificationTest[
    With[{handle = Wolfram`LeanLink`Private`extractHandle[$lean]},
        Block[{
            Wolfram`LeanLink`Private`$kinds = <||>,
            Wolfram`LeanLink`Private`$universes = <||>,
            Wolfram`LeanLink`Private`$inductives = <||>,
            Wolfram`LeanLink`Private`$primaries = <||>,
            Wolfram`LeanLink`Private`$owners = <||>,
            Wolfram`LeanLink`Private`$used = <||>,
            Wolfram`LeanLink`Private`$handle = handle,
            Wolfram`LeanLink`Private`$environmentTerms = First[$lean],
            shim,
            inductives,
            walked
        },
            shim = Wolfram`LeanLink`Private`bridgeCone[{"Nat.zero_add", "List.foldl"}];
            inductives = Wolfram`LeanLink`Private`$inductives;
            Wolfram`LeanLink`Private`$kinds = <||>;
            Wolfram`LeanLink`Private`$universes = <||>;
            Wolfram`LeanLink`Private`$inductives = <||>;
            walked = Wolfram`LeanLink`Private`coneOrder[{"Nat.zero_add", "List.foldl"}];
            {shim === walked, AllTrue[Keys[inductives], Function[name, inductives[name] === Wolfram`LeanLink`Private`readInductiveInformation[name]]]}
        ]
    ]
    ,
    {True, True}
    ,
    TestID -> "Shim-cone-walk-is-coneOrder"
]

(* the fields of a cone read as one table give the records that reading each field gives *)
VerificationTest[
    With[{table = LeanToTypeTheory[$lean, "List.foldl_cons"]},
        Block[{Wolfram`LeanLink`Private`fieldsTableQ, Wolfram`LeanLink`Private`bridgeConeQ},
            Wolfram`LeanLink`Private`fieldsTableQ[] = False;
            Wolfram`LeanLink`Private`bridgeConeQ[] = False;
            With[{fields = LeanToTypeTheory[$lean, "List.foldl_cons"]},
                {Keys[table] === Keys[fields], First[table]["Records"] === First[fields]["Records"]}
            ]
        ]
    ]
    ,
    {True, True}
    ,
    TestID -> "Fields-table-gives-the-records-each-field-gives"
]

VerificationTest[
    With[{env = LeanToTypeTheory[$lean, "And.comm"]},
        {Head[env], KeyExistsQ[env, InductiveRecursor["And"]], MatchQ[TypeTheoryCheck[env], True | _Success]}
    ]
    ,
    {TypeTheoryEnvironment, True, True}
    ,
    TestID -> "LeanToTypeTheory-And-comm-replays"
]

VerificationTest[
    $zeroAdd = LeanToTypeTheory[$lean, "Nat.zero_add"];
    {Length[$zeroAdd], Information[$zeroAdd, "NaturalNumbers"]["Type"], MatchQ[TypeTheoryCheck[$zeroAdd], True | _Success]}
    ,
    {43, "Nat", True}
    ,
    TestID -> "LeanToTypeTheory-Nat-zero_add-cone-with-structures"
]

VerificationTest[
    MatchQ[
        TypeTheoryCheck[
            TypeTheoryTerm[Construct["Nat.zero_add", 5], $zeroAdd],
            TypeTheoryTerm[Construct[Subscript["Eq", 1], "Nat", Construct[Subscript["HAdd.hAdd", 0, 0, 0], "Nat", "Nat", "Nat", Construct[Subscript["instHAdd", 0], "Nat", "instAddNat"], 0, 5], 5]]
        ]
        ,
        True | _Success
    ]
    ,
    True
    ,
    TestID -> "LeanToTypeTheory-imported-theorem-is-usable"
]

VerificationTest[
    With[{rebuilt = TypeTheoryEnvironment[TypeTheoryEnvironment[Information[$zeroAdd, "Rules"]], Normal[$zeroAdd]]},
        {Sort[Keys[rebuilt]] === Sort[Keys[$zeroAdd]], AllTrue[Keys[$zeroAdd], rebuilt[#] === $zeroAdd[#]&]}
    ]
    ,
    {True, True}
    ,
    TestID -> "LeanToTypeTheory-an-imported-environment-rebuilds-from-Normal"
]

VerificationTest[Last[Keys[LeanToTypeTheory[$lean["bridgeProbe"]]]], "bridgeProbe", TestID -> "LeanToTypeTheory-LeanTerm"]

VerificationTest[
    With[{environment = LeanToTypeTheory[LeanImportString["def greeting : String := \"hi\""], "greeting"]},
        {KeyExistsQ[environment, "greeting"], KeyExistsQ[environment, "String.ofList"], KeyExistsQ[environment, "Char.ofNat"]}
    ]
    ,
    {True, True, True}
    ,
    TestID -> "LeanToTypeTheory-a-string-literal-is-written-as-Lean-reads-it"
]

(* a universe parameter that occurs in a field but not in the type, as Lean.ToLevel's *)
VerificationTest[
    With[{environment = LeanToTypeTheory[LeanImportString["structure FieldLevel.{u} : Type where\n  level : Nat\n  proof : Sort u → True"], "FieldLevel"]},
        {KeyExistsQ[environment, "FieldLevel"], KeyExistsQ[environment, "FieldLevel.mk"]}
    ]
    ,
    {True, True}
    ,
    TestID -> "LeanToTypeTheory-a-universe-parameter-only-a-field-mentions"
]

(* a definition a macro makes has a hygienic name, x._@.M.3._hygCtx._hyg.8, which String.toName cannot parse *)
VerificationTest[
    With[{environment = LeanToTypeTheory[LeanImportString["macro \"hygienic\" : command => `(def hidden : Nat := 1\ndef $(Lean.mkIdent `visible) : Nat := hidden + 1)\nhygienic"], "visible"]},
        {KeyExistsQ[environment, "visible"], AnyTrue[Keys[environment], StringQ[#] && StringStartsQ[#, "hidden._@."]&]}
    ]
    ,
    {True, True}
    ,
    TestID -> "LeanToTypeTheory-a-hygienic-name-imports"
]

VerificationTest[
    With[{environment = LeanToTypeTheory[LeanImportString["theorem belowPower : 2 ^ 64 - 1 < 2 ^ 64 := by decide"], "belowPower"]},
        {KeyExistsQ[environment, "belowPower"], Information[environment, "NaturalNumbers"]["Operations"][["LessEqual"]]}
    ]
    ,
    {True, "Nat.ble"}
    ,
    TestID -> "LeanToTypeTheory-Lean-arithmetic-computes-on-literals"
]

(* an opaque constant is an opaque definition since TypeTheory 0.14, whose value its kernel checks; before,
   it is an axiom *)
$opaqueDefinitions = KeyExistsQ[Association[Options[TypeTheoryDefinition]], "Opaque"]

VerificationTest[
    With[{environment = LeanToTypeTheory[LeanImportString[{"opaque secret : Nat := 42", "opaque hidden : Nat", "theorem secretSelf : secret = secret := rfl"}], {"secretSelf", "hidden"}]},
        {
            Lookup[Information[environment, "Kinds"], "Opaque", 0],
            Sort[Information[environment, "Axioms"]],
            DefinitionallyEqualQ[TypeTheoryTerm["secret", environment], TypeTheoryTerm[42, environment]],
            MatchQ[TypeTheoryCheck[environment], _Success]
        }
    ]
    ,
    If[$opaqueDefinitions, {2, {}, False, True}, {0, {"hidden", "secret"}, False, True}]
    ,
    TestID -> "LeanToTypeTheory-an-opaque-is-checked-and-never-unfolds"
]

VerificationTest[
    With[{
        environment = LeanToTypeTheory[
            LeanImportString[
                "mutual\ninductive Even : Nat → Prop\n  | zero : Even 0\n  | succ {n : Nat} : Odd n → Even (n + 1)\ninductive Odd : Nat → Prop\n  | succ {n : Nat} : Even n → Odd (n + 1)\nend\ninductive Rose where\n  | node : Nat → List Rose → Rose"
            ]
            ,
            {"Even", "Rose"}
        ]
    },
        {Select[Keys[environment], Function[key, ! FreeQ[key, "Even" | "Odd" | "Rose"]]], MatchQ[TypeTheoryCheck[environment], _Success]}
    ]
    ,
    {{"Even", "Odd", InductiveRecursor["Even"], InductiveRecursor["Odd"], "Rose", InductiveRecursor["Rose"], InductiveRecursor["Rose", 1]}, True}
    ,
    TestID -> "LeanToTypeTheory-mutual-and-nested-types-import-with-Lean's-recursors"
]

VerificationTest[
    With[{
        source = TypeTheoryToLean[
            TypeTheoryEnvironment[
                TypeTheoryEnvironment["Prelude"]
                ,
                {
                    TypeTheoryInductiveType[
                        {Even -> TypeSpecifier[{NonNegativeIntegers} -> TypeUniverse[0]], Odd -> TypeSpecifier[{NonNegativeIntegers} -> TypeUniverse[0]]}
                        ,
                        {
                            EvenZero -> Even[0],
                            EvenSuccessor -> ForAll[{TypedImplicit[n, NonNegativeIntegers], Typed[h, Odd[n]]}, Even[n + 1]],
                            OddSuccessor -> ForAll[{TypedImplicit[n, NonNegativeIntegers], Typed[h, Even[n]]}, Odd[n + 1]]
                        }
                    ]
                    ,
                    TypeTheoryTheorem[TwoEven, Even[2], EvenSuccessor[OddSuccessor[EvenZero]]]
                }
            ]
            ,
            TwoEven
        ]
    },
        {StringContainsQ[source, "mutual\ninductive TypeTheory.Even"], FailureQ[LeanImportString[source]]}
    ]
    ,
    {True, False}
    ,
    TestID -> "TypeTheoryToLean-a-mutual-block-is-written-as-Lean's-mutual-block"
]

$funext = LeanToTypeTheory[$lean, "funext"]

(* Lean's quotient types are TypeTheory's own, declared at once with Lean's names, since TypeTheory 0.13;
   before, they compute by rewrite rules *)
$nativeQuotients = TrueQ[TypeTheoryRules["CalculusOfInductiveConstructions"]["Quotients"]]

VerificationTest[
    {Information[$funext, "RewriteRules"], Lookup[Information[$funext, "Kinds"], "Quotient", 0], MatchQ[TypeTheoryCheck[$funext], True | _Success], StringQ[TypeTheoryToLean[$funext, "funext"]]},
    If[$nativeQuotients, {{}, 4, True, True}, {{"Quot.lift computes", "Quot.ind computes"}, 0, True, True}],
    TestID -> "LeanToTypeTheory-quotients-are-TypeTheory's-own"
]

VerificationTest[
    Internal`InheritedBlock[
        {Wolfram`LeanLink`Private`typeTheoryLibraryNames}
        ,
        Wolfram`LeanLink`Private`typeTheoryLibraryNames[] := Throw["UnexpectedLibraryLoad", "LeanImport"];
        Catch[StringQ[TypeTheoryToLean[$funext, "funext"]], "LeanImport"]
    ]
    ,
    True
    ,
    TestID -> "Exporting-a-standalone-Lean-import-does-not-build-unrelated-TypeTheory-libraries"
]

(* under rules without quotients they are axioms, computing by rewrite rules where the rules allow those *)
VerificationTest[
    With[{
        withoutQuotients = If[$nativeQuotients, TypeTheoryRules["CalculusOfInductiveConstructions", "Quotients" -> False], TypeTheoryRules["CalculusOfInductiveConstructions"]],
        rewriting = If[$nativeQuotients, TypeTheoryRules["CalculusOfInductiveConstructions", "Quotients" -> False, "RewriteRules" -> True], TypeTheoryRules["CalculusOfInductiveConstructions", "RewriteRules" -> True]]
    },
        {
            Information[LeanToTypeTheory[$lean, "funext", "Environment" -> TypeTheoryEnvironment[rewriting]], "RewriteRules"],
            StringContainsQ[LeanToTypeTheory[$lean, "funext", "Environment" -> TypeTheoryEnvironment[withoutQuotients]]["Message"], "whose rules have quotients"]
        }
    ]
    ,
    {{"Quot.lift computes", "Quot.ind computes"}, True}
    ,
    TestID -> "LeanToTypeTheory-quotients-without-the-rules-for-them"
]

(* a batch that fails is added again one constant at a time to name the constant: a replay that fails as the batch did
   names it, and one that fails in another way, as at the symbolic kernel's recursion limit, leaves the batch's failure
   the failure and is kept beside it *)
VerificationTest[
    With[{
        batch = Failure["TypeMismatch", <|"MessageTemplate" -> "a term does not have the type expected there."|>],
        limit = Failure["RecursionLimit", <|"MessageTemplate" -> "The computation goes deeper than the kernel can recurse."|>]
    },
        With[{same = Wolfram`LeanLink`Private`locatedFailure["c", batch, batch, False], other = Wolfram`LeanLink`Private`locatedFailure["c", batch, limit, False]},
            {
                {same["Constant"], same["TypeTheoryFailure"], KeyExistsQ[Last[same], "ReplayFailure"]},
                {other["TypeTheoryFailure"], KeyExistsQ[Last[other], "Constant"], other["ReplayConstant"], other["ReplayFailure"]["Constant"], other["ReplayFailure"]["TypeTheoryFailure"]},
                StringContainsQ[other["Message"], "rejects the import: a term does not have the type expected there."],
                StringContainsQ[other["ReplayFailure"]["Message"], "rejects the Lean constant c: The computation goes deeper"]
            }
        ]
    ]
    ,
    {{"c", "TypeMismatch", False}, {"TypeMismatch", False, "c", "c", "RecursionLimit"}, True, True}
    ,
    TestID -> "A-replay-that-fails-in-another-way-keeps-the-batch-failure"
]

(* ================================================================ *)
(* To Lean                                                           *)
(* ================================================================ *)

$prelude = TypeTheoryEnvironment["Prelude"]

$proof = TypeTheoryProof[
    ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n]
    ,
    $prelude
    ,
    {
        TypeTheoryTactic["Introduce", n],
        TypeTheoryTactic["Induction", n],
        TypeTheoryTactic["Reflexivity"],
        TypeTheoryTactic["Introduce", k, ih],
        TypeTheoryTactic["Exact", "equalityCongruence"["successor", ih]]
    }
]

$proved = Append[$prelude, TypeTheoryTheorem[ZeroLeftIdentity, $proof]]

VerificationTest[
    StringContainsQ[TypeTheoryToLean[$proved, ZeroLeftIdentity], {"theorem TypeTheory.equalityCongruence.{u, v}", "theorem TypeTheory.ZeroLeftIdentity"}, IgnoreCase -> False],
    True,
    TestID -> "TypeTheoryToLean-writes-the-theorem-and-its-dependencies"
]

VerificationTest[
    With[{compiled = LeanImportString[TypeTheoryToLean[$proved, ZeroLeftIdentity]]},
        compiled["TypeTheory.ZeroLeftIdentity"]["TypeForm"]
    ]
    ,
    "\[ForAll] (n : Nat), Nat.add 0 n = n"
    ,
    TestID -> "TypeTheoryToLean-Lean-kernel-checks-the-proof"
]

$wrapped = TypeTheoryEnvironment[
    $prelude
    ,
    {
        TypeTheoryInductiveType[
            Wrapper,
            ForAll[{Typed[A, TypeUniverse[u]]}, TypeUniverse[Max[1, u]]],
            {WrapperIntroduction -> ForAll[{Annotation[Typed[A, TypeUniverse[u]], "Implicit"], Typed[x, A]}, Wrapper[A]]}
        ]
        ,
        TypeTheoryDefinition[
            Unwrap,
            Function[{Annotation[Typed[A, TypeUniverse[u]], "Implicit"], Typed[w, Wrapper[A]]}, InductiveRecursor[Wrapper][Function[{Typed[t, Wrapper[A]]}, A], Function[{Typed[x, A]}, x], w]]
        ]
    }
]

VerificationTest[
    With[{compiled = LeanImportString[TypeTheoryToLean[$wrapped, Unwrap]]},
        compiled["TypeTheory.Unwrap"]["TypeForm"]
    ]
    ,
    "{A : Sort u} \[RightArrow] TypeTheory.Wrapper A \[RightArrow] A"
    ,
    TestID -> "TypeTheoryToLean-universe-polymorphic-inductive-type"
]

VerificationTest[
    With[{
        sorts = TypeTheoryEnvironment[
            $prelude
            ,
            {
                TypeTheoryDefinition[PlainIdentity, Function[{TypedImplicit[A, TypeUniverse[u]], Typed[x, A]}, x], "UniverseParameters" -> {u}]
                ,
                TypeTheoryDefinition[
                    SortIdentity,
                    Typed[Function[{Typed[x, TypeUniverse[u]]}, Construct[Subscript[PlainIdentity, u + 1], TypeUniverse[u], x]], ForAll[{Typed[x, TypeUniverse[u]]}, TypeUniverse[u]]],
                    "UniverseParameters" -> {u}
                ]
            }
        ]
    },
        LeanImportString[TypeTheoryToLean[sorts, SortIdentity]]["TypeTheory.SortIdentity"]["TypeForm"]
    ]
    ,
    "Sort u \[RightArrow] Sort u"
    ,
    TestID -> "TypeTheoryToLean-a-sort-given-as-an-argument-is-parenthesized"
]

VerificationTest[
    With[{source = TypeTheoryToLean[$prelude, "excludedMiddle"]},
        {
            StringFreeQ[source, "axiom "],
            AllTrue[{"@propext", "@funext", "@Classical.choice"}, Function[name, StringContainsQ[source, name]]],
            LeanImportString[source]["TypeTheory.excludedMiddle"]["TypeForm"]
        }
    ]
    ,
    {True, True, "\[ForAll] (p : Prop), p \[Or] \[Not]p"}
    ,
    TestID -> "TypeTheoryToLean-the-prelude-axioms-are-Lean-axioms"
]

$booleans = Append[
    $prelude
    ,
    TypeTheoryTheorem[
        NegationTwice,
        ForAll[{Typed[b, Booleans]}, Not[Not[b]] == b],
        Function[{Typed[b, Booleans]}, InductiveRecursor[Booleans][Function[{Typed[t, Booleans]}, Not[Not[t]] == t], "equalityReflexivity"[False], "equalityReflexivity"[True], b]]
    ]
]

VerificationTest[
    With[{source = TypeTheoryToLean[$booleans, NegationTwice]},
        {StringFreeQ[source, "inductive "], LeanImportString[source]["TypeTheory.NegationTwice"]["TypeForm"]}
    ]
    ,
    {True, "\[ForAll] (b : Bool), (!!b) = b"}
    ,
    TestID -> "TypeTheoryToLean-the-Booleans-are-Lean-Bool"
]

(* TypeTheory 0.24's lists, {A} with {} and Prepend, are Lean's List: none is declared, and a proof by the recursor of
   lists checks in Lean's kernel *)

VerificationTest[
    With[{
        source = TypeTheoryToLean[
            Append[
                $prelude
                ,
                TypeTheoryTheorem[
                    ListSelf
                    ,
                    ForAll[{Typed[l, {NonNegativeIntegers}]}, l == l]
                    ,
                    Function[{Typed[l, {NonNegativeIntegers}]},
                        InductiveRecursor[List][
                            Function[{Typed[k, {NonNegativeIntegers}]}, k == k],
                            "equalityReflexivity"[Typed[{}, {NonNegativeIntegers}]],
                            Function[{Typed[x, NonNegativeIntegers], Typed[t, {NonNegativeIntegers}], Typed[ih, t == t]}, "equalityReflexivity"[Prepend[x][t]]],
                            l
                        ]
                    ]
                ]
            ]
            ,
            ListSelf
        ]
    },
        {StringFreeQ[source, "inductive "], AllTrue[{"@List.rec", "@List.nil", "@List.cons"}, StringContainsQ[source, #]&], First[LeanImportString[source]["TypeTheory.ListSelf"]["KernelCheck"]]}
    ]
    ,
    {True, True, "KernelChecked"}
    ,
    TestID -> "TypeTheoryToLean-lists-are-Lean-lists"
]

(* a string name that one of TypeTheory's library environments declares is TypeTheory's, not Lean's: the
   WolframLanguage environment's "sequenceOf" (TypeTheory 0.27) and the Integers' theorems are declared *)

VerificationTest[
    If[ KeyExistsQ[TypeTheoryEnvironment["WolframLanguage"], "sequenceOf"],
        With[{sequences = TypeTheoryToLean[TypeTheoryEnvironment["WolframLanguage"], "sequenceOfPrepend"], integers = TypeTheoryToLean[TypeTheoryEnvironment["Integers"], "integerAdditionCommutativity"]},
            {
                StringContainsQ[sequences, "inductive TypeTheory.sequenceOf"],
                MatchQ[LeanImportString[sequences], _LeanEnvironment],
                First[LeanImportString[integers]["TypeTheory.integerAdditionCommutativity"]["KernelCheck"]]
            }
        ]
        ,
        {True, True, "KernelChecked"}
    ]
    ,
    {True, True, "KernelChecked"}
    ,
    TestID -> "TypeTheoryToLean-library-string-names-are-TypeTheory's"
]

VerificationTest[
    If[ $opaqueDefinitions,
        With[{
            source = TypeTheoryToLean[
                TypeTheoryEnvironment[
                    $prelude,
                    {TypeTheoryDefinition[Secret, Typed[42, NonNegativeIntegers], "Opaque" -> True], TypeTheoryTheorem[SecretSelf, Secret == Secret, "equalityReflexivity"[Secret]]}
                ],
                SecretSelf
            ]
        },
            {StringContainsQ[source, "noncomputable opaque TypeTheory.Secret : @Nat"], LeanImportString[source]["TypeTheory.Secret"]["Kind"]}
        ]
        ,
        {True, "opaque"}
    ]
    ,
    {True, "opaque"}
    ,
    TestID -> "TypeTheoryToLean-an-opaque-definition-is-Lean's-opaque"
]

VerificationTest[First @ TypeTheoryToLean[$prelude, NotAConstant], "UnknownConstant", TestID -> "TypeTheoryToLean-unknown-constant"]

$rewriting = TypeTheoryRules["CalculusOfInductiveConstructions", "RewriteRules" -> True]

$bits = {TypeTheoryInductiveType[Bit, TypeUniverse[1], {BitZero -> Bit, BitOne -> Bit}], TypeTheoryAxiom[Flip, TypeSpecifier[{Bit} -> Bit]]}

VerificationTest[
    {
        First @ TypeTheoryToLean[TypeTheoryEnvironment["HomotopyTypeTheory"], "universeNotSet"],
        First @ TypeTheoryToLean[TypeTheoryEnvironment[$rewriting, Append[$bits, TypeTheoryRewriteRule[FlipZero, Flip[BitZero] -> BitOne]]], Flip],
        StringContainsQ[TypeTheoryToLean[TypeTheoryEnvironment[$rewriting, $bits], Flip], "axiom TypeTheory.Flip"]
    }
    ,
    {"UnsupportedRules", "UnsupportedRules", True}
    ,
    TestID -> "TypeTheoryToLean-refuses-rules-Lean-does-not-have"
]

(* the recursor Lean makes for an inductive type written here takes its constructors' implicit binders, so a
   minor premise written as a plain fun would get implicit lambdas from Lean's elaborator *)

VerificationTest[Head[LeanImportString[TypeTheoryToLean[$prelude, Keys[$prelude]]]], LeanEnvironment, TestID -> "TypeTheoryToLean-the-whole-prelude-compiles"]

(* the prelude names its internal constants by strings, as "equal", which are its own and not Lean's; a type
   with instances is a class, and an instance-implicit binder of a type Lean has as no class is implicit;
   the prelude has instances since TypeTheory 0.13 *)

VerificationTest[
    If[ KeyExistsQ[$prelude, "trueDecidable"],
        With[{source = TypeTheoryToLean[$prelude, {"decideSoundness", "naturalNumberEqualityDecidable"}]},
            {
                StringContainsQ[source, "class inductive TypeTheory.Decidable"]
                ,
                StringContainsQ[source, "@[instance] noncomputable def TypeTheory.naturalNumberEqualityDecidable"]
                ,
                StringContainsQ[source, "noncomputable def TypeTheory.equal :"]
                ,
                StringContainsQ[source, "[d : (@TypeTheory.Decidable p)]"]
                ,
                StringContainsQ[
                    TypeTheoryToLean[
                        TypeTheoryEnvironment[$prelude, {TypeTheoryAxiom[Reflexive, ForAll[{TypedImplicit[n, NonNegativeIntegers], Annotation[Typed[h, n == n], "InstanceImplicit"]}, True]]}],
                        Reflexive
                    ],
                    "{h : (@Eq.{1} @Nat n n)}"
                ]
            }
        ]
        ,
        {True, True, True, True, True}
    ]
    ,
    {True, True, True, True, True}
    ,
    TestID -> "TypeTheoryToLean-writes-the-prelude's-string-names-classes-and-instances"
]

(* TypeTheory's pairs and disjoint unions are Lean's Prod and Sum: neither is declared, and proofs by their recursors
   check in Lean's kernel *)

VerificationTest[
    With[{pairs = CartesianProductType[NonNegativeIntegers, Booleans], unions = DisjointUnionType[NonNegativeIntegers, Booleans]},
        With[{
            environment = TypeTheoryEnvironment[
                $prelude
                ,
                {
                    TypeTheoryTheorem[
                        PairSelf
                        ,
                        ForAll[{Typed[p, pairs]}, p == p]
                        ,
                        Function[{Typed[p, pairs]},
                            InductiveRecursor[CartesianProductType][
                                Function[{Typed[q, pairs]}, q == q],
                                Function[{Typed[x, NonNegativeIntegers], Typed[y, Booleans]}, "equalityReflexivity"["pair"[x, y]]],
                                p
                            ]
                        ]
                    ]
                    ,
                    TypeTheoryTheorem[
                        UnionSelf
                        ,
                        ForAll[{Typed[s, unions]}, s == s]
                        ,
                        Function[{Typed[s, unions]},
                            InductiveRecursor[DisjointUnionType][
                                Function[{Typed[t, unions]}, t == t],
                                Function[{Typed[x, NonNegativeIntegers]}, "equalityReflexivity"[Typed["left"[x], unions]]],
                                Function[{Typed[y, Booleans]}, "equalityReflexivity"[Typed["right"[y], unions]]],
                                s
                            ]
                        ]
                    ]
                }
            ]
        },
            With[{pair = TypeTheoryToLean[environment, PairSelf], union = TypeTheoryToLean[environment, UnionSelf]},
                {
                    StringFreeQ[pair <> union, "inductive "],
                    AllTrue[{"@Prod.rec", "@Prod.mk"}, StringContainsQ[pair, #]&] && AllTrue[{"@Sum.rec", "@Sum.inl", "@Sum.inr"}, StringContainsQ[union, #]&],
                    First[LeanImportString[pair]["TypeTheory.PairSelf"]["KernelCheck"]],
                    First[LeanImportString[union]["TypeTheory.UnionSelf"]["KernelCheck"]]
                }
            ]
        ]
    ]
    ,
    {True, True, "KernelChecked", "KernelChecked"}
    ,
    TestID -> "TypeTheoryToLean-pairs-and-disjoint-unions-are-Lean's-Prod-and-Sum"
]

(* a term in Lean's names is displayed in the Wolfram Language's notation, with the parentheses the operators need,
   and in Lean's names with $LeanNotation off *)

$notationTerm = TypeTheoryTerm["Eq"["HMul.hMul"["HAdd.hAdd"["a", "b"], "HMod.hMod"["c", "d"]], "OfNat.ofNat"[0]]]

$notationText[boxes_] := StringJoin[Cases[boxes, _String, Infinity]]

VerificationTest[
    With[{text = $notationText[ToBoxes[$notationTerm]]},
        {StringFreeQ[text, "HAdd" | "HMul" | "HMod" | "OfNat" | "Eq"], StringContainsQ[text, "("] && StringContainsQ[text, "+"] && StringContainsQ[text, "mod"]}
    ]
    ,
    {True, True}
    ,
    TestID -> "LeanNotation-Lean-names-are-displayed-as-operators"
]

VerificationTest[
    Block[{$LeanNotation = False},
        With[{text = $notationText[ToBoxes[$notationTerm]]},
            AllTrue[{"HAdd.hAdd", "HMul.hMul", "HMod.hMod", "OfNat.ofNat", "Eq"}, StringContainsQ[text, #]&]
        ]
    ]
    ,
    True
    ,
    TestID -> "LeanNotation-off-shows-Lean-names"
]

(* an existential shows its variable and type below the quantifier, and the notation applies inside its body;
   TypeTheory gives a rule the function a constant is applied to from 0.45 *)
VerificationTest[
    With[{text = $notationText[ToBoxes[TypeTheoryTerm["Exists"[Function[{Typed["n", "Nat"]}, "Eq"["HAdd.hAdd"["n", "OfNat.ofNat"[1]], "OfNat.ofNat"[2]]]]]]]},
        {StringContainsQ[text, "\[Exists]"], StringFreeQ[text, "Exists" | "Eq" | "HAdd" | "OfNat"], StringContainsQ[text, "Nat"] && StringContainsQ[text, "+"]}
    ]
    ,
    {True, True, True}
    ,
    TestID -> "LeanNotation-Exists-is-a-quantifier"
]

(* a constant given other arguments than its notation takes is shown as it is *)
VerificationTest[StringContainsQ[$notationText[ToBoxes[TypeTheoryTerm["Eq"["a"]]]], "Eq"], True, TestID -> "LeanNotation-leaves-other-arities"]

(* where TypeTheory shows types on mouseover, as in a notebook, a literal comes to the notation with its type's tooltip
   (TypeTheory 0.48), and is still shown as the number *)
VerificationTest[
    Block[{env = LeanToTypeTheory[LeanImportString["theorem notationTooltipLiteral : 2 ^ 5 = 32 := rfl"], "notationTooltipLiteral"], previous = Environment["TYPETHEORY_NOTEBOOK_BOXES"], text},
        WithCleanup[
            SetEnvironment["TYPETHEORY_NOTEBOOK_BOXES" -> "True"],
            text = $notationText[ToBoxes[TypeTheoryCheck[TypeTheoryTerm["notationTooltipLiteral", env]]] //. TooltipBox[shown_, ___] :> shown],
            SetEnvironment["TYPETHEORY_NOTEBOOK_BOXES" -> If[StringQ[previous], previous, None]]
        ];
        {StringFreeQ[text, "OfNat"], StringContainsQ[text, "32"]}
    ]
    ,
    {True, True}
    ,
    TestID -> "LeanNotation-literals-with-type-tooltips"
]

(* Times, Power, Subtract and the predecessor are Lean's Nat.mul, Nat.pow, Nat.sub and Nat.pred, as Plus is Nat.add: the
   prelude's theorems about them still check in Lean's kernel, and a product of large literals checks at once, where TypeTheory's own recursion was unfolded a unit at a time *)

VerificationTest[
    With[{
        theorems = TypeTheoryToLean[
            $prelude,
            {"multiplicationCommutativity", "multiplicationAssociativity", "multiplicationDistributivityLeft", "powerAddition", "subtractionSuccessor", "subtractionSelf", "predecessorLessEqual"}
        ],
        large = TypeTheoryToLean[
            TypeTheoryEnvironment[$prelude, {TypeTheoryTheorem[LargeProduct, Subtract[2^64, 1] * 1000 == 18446744073709551615000, "equalityReflexivity"[18446744073709551615000]]}],
            LargeProduct
        ]
    },
        {
            StringFreeQ[theorems <> large, "TypeTheory.Times" | "TypeTheory.Power" | "TypeTheory.Subtract" | "TypeTheory.NaturalNumberPredecessor"]
            && AllTrue[{"@Nat.mul", "@Nat.pow", "@Nat.sub", "@Nat.pred"}, StringContainsQ[theorems, #]&]
            ,
            First[LeanImportString[theorems]["TypeTheory.multiplicationAssociativity"]["KernelCheck"]]
            ,
            First[LeanImportString[large]["TypeTheory.LargeProduct"]["KernelCheck"]]
        }
    ]
    ,
    {True, "KernelChecked", "KernelChecked"}
    ,
    TestID -> "TypeTheoryToLean-Times-Power-and-Subtract-are-Lean's"
]

If[ MemberQ[First /@ Options[TypeTheoryTheorem], "Tactics"],
    VerificationTest[
        Block[{lean, goal, tactics, proof, environment, source},
            lean = LeanImportString["theorem authoredIdentity : forall (p : Prop), p -> p := by\n  intro p h\n  exact h\ntheorem termIdentity : True := True.intro"];
            WithCleanup[
                goal = TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[p, p]]];
                tactics = LeanTacticsToTypeTheory[lean["authoredIdentity"], goal];
                proof = Fold[Function[{state, step}, step[state]], goal, tactics];
                environment = TypeTheoryEnvironment[{TypeTheoryTheorem[TacticExportIdentity, proof]}];
                source = TypeTheoryToLean[environment, TacticExportIdentity, "ProofStyle" -> "Tactics", "LeanEnvironment" -> lean];
                {
                    environment[TacticExportIdentity]["Tactics"] === tactics,
                    MatchQ[LeanTacticsToTypeTheory[lean["termIdentity"], goal], Failure["LeanTacticSource", _]],
                    StringQ[source] && StringContainsQ[source, " := by\n  intro p h\n  exact h"]
                }
                ,
                LeanFreeEnvironment[lean]
            ]
        ]
        ,
        {True, True, True}
        ,
        TestID -> "Lean-authored-tactics-replay-and-export-to-checked-Lean"
    ]
]

(* The Basic Examples proof opens two goals. The successor names are case
   binders in Lean, and an Introduce after the base proof in TypeTheory. *)
$zeroLeftGoal = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], $prelude]

$zeroLeftSteps = {
    TypeTheoryTactic["Introduce", "n"],
    TypeTheoryTactic["Induction", "n"],
    TypeTheoryTactic["Reflexivity"],
    TypeTheoryTactic["Introduce", "k", "ih"],
    TypeTheoryTactic["Exact", "equalityCongruence"["successor", "ih"]]
}

If[ MemberQ[First /@ Options[TypeTheoryTheorem], "Tactics"],
    VerificationTest[
        Block[{source, lean, term, steps, replayed, fresh},
            source = TypeTheoryToLean[$proved, ZeroLeftIdentity, "ProofStyle" -> "Tactics"];
            If[! StringQ[source], Return[source, Block]];
            lean = LeanImportString[source];
            WithCleanup[
                term = lean["TypeTheory.ZeroLeftIdentity"];
                steps = LeanTacticsToTypeTheory[term, $zeroLeftGoal];
                If[FailureQ[steps], Return[steps, Block]];
                replayed = Fold[Function[{state, step}, step[state]], $zeroLeftGoal, steps];
                fresh = TypeTheoryEnvironment[$prelude, {TypeTheoryTheorem[ZeroLeftIdentity, replayed]}];
                {
                    StringCount[source, "theorem "] === 1 && StringFreeQ[source, "@Nat.rec" | "sorry" | "TypeTheory.equalityCongruence"],
                    StringContainsQ[source, " := by\n  intro n\n  induction n\n  case zero =>\n    rfl\n  case succ k ih =>\n    exact (congrArg Nat.succ ih)"],
                    term["Kind"],
                    term["Axioms"],
                    First[term["KernelCheck"]],
                    steps === $zeroLeftSteps,
                    ! KeyExistsQ[$prelude, ZeroLeftIdentity] && replayed["Goals"] === {} && fresh[ZeroLeftIdentity]["Tactics"] === steps,
                    MatchQ[TypeTheoryCheck[TypeTheoryTerm[ZeroLeftIdentity[7], fresh], TypeTheoryTerm[0 + 7 == 7]], _Success],
                    StringContainsQ[TypeTheoryToLean[$proved, ZeroLeftIdentity], "@Nat.rec"]
                }
                ,
                LeanFreeEnvironment[lean]
            ]
        ]
        ,
        {True, True, "theorem", {}, "KernelChecked", True, True, True, True}
        ,
        TestID -> "ZeroLeftIdentity-round-trips-through-checked-Lean-cases-without-importing-a-proof-term"
    ]
]

VerificationTest[
    LeanTacticsToTypeTheory["by\n  intro n\n  induction n with\n  | zero => rfl\n  | succ k ih => exact congrArg Nat.succ ih", $zeroLeftGoal],
    $zeroLeftSteps,
    TestID -> "Lean-induction-with-branches-replays-in-the-prelude"
]

VerificationTest[
    LeanTacticsToTypeTheory["by\n  intro n\n  induction n with\n  | succ k ih => exact congrArg Nat.succ ih\n  | zero => rfl", $zeroLeftGoal],
    $zeroLeftSteps,
    TestID -> "Lean-induction-checks-both-orders-of-the-explicit-branch-tags"
]

VerificationTest[
    Block[{goal, script, proved, source},
        goal = TypeTheoryProof[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[a == b, b == a]], $prelude];
        script = LeanTacticsToTypeTheory["by intro a b h\nrw [← h]", goal];
        proved = Fold[#2[#1]&, goal, script];
        source = TypeTheoryToLean[TypeTheoryEnvironment[$prelude, {TypeTheoryTheorem[ReverseProof, proved]}], ReverseProof, "ProofStyle" -> "Tactics"];
        {MatchQ[script, {_, TypeTheoryTactic["Rewrite", "h", "RightToLeft"]}], proved["Goals"], StringContainsQ[source, "rw [← h]"]}
    ]
    ,
    {True, {}, True}
    ,
    TestID -> "Source-rewrite-preserves-the-direction-and-closing-reflexivity"
]

VerificationTest[
    Block[{goal, script},
        goal = TypeTheoryProof[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[a == b, And[b == a, b == b]]], $prelude];
        script = LeanTacticsToTypeTheory["by intro a b h\nconstructor\nrw [← h]\nrfl", goal];
        {
            MatchQ[script, {_, TypeTheoryTactic["Constructor"], TypeTheoryTactic["Rewrite", "h", "RightToLeft"], TypeTheoryTactic["Reflexivity"]}],
            MatchQ[LeanTacticsToTypeTheory["by intro a b h\nconstructor\nrw [← h, ← h]", goal], Failure["UnsupportedLeanTactic", _]]
        }
    ]
    ,
    {True, True}
    ,
    TestID -> "A-rewrite-that-closes-one-goal-leaves-the-next-goal-alone"
]

VerificationTest[
    AllTrue[
        {
            "case succ k ih => rfl\ncase zero => exact congrArg Nat.succ ih",
            "case zero => rfl\nexact congrArg Nat.succ ih",
            "case zero => rfl\ncase succ k => exact congrArg Nat.succ k",
            "case zero => rfl\ncase succ k k => exact congrArg Nat.succ k",
            "case zero => rfl\ncase succ k ih =>",
            "case zero => rfl\ncase succ k ih => exact congrArg Nat.succ ih\ncase zero => rfl",
            "case zero => rfl\ncase succ k ih => induction k"
        }
        ,
        Function[cases, FailureQ[LeanTacticsToTypeTheory["intro n\ninduction n\n" <> cases, $zeroLeftGoal]]]
    ]
    ,
    True
    ,
    TestID -> "Lean-induction-rejects-missing-mislabelled-and-unsupported-branches"
]

VerificationTest[
    LeanTacticsToTypeTheory["intro p congrArg\nexact congrArg", TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[p, p]], $prelude]],
    {TypeTheoryTactic["Introduce", "p", "congrArg"], TypeTheoryTactic["Exact", "congrArg"]},
    TestID -> "Local-tactic-names-shadow-Lean-prelude-spellings"
]

VerificationTest[
    With[{env = TypeTheoryEnvironment[$prelude, {TypeTheoryTheorem[OnlyTerm, 1 == 1, "equalityReflexivity"[1]]}]},
        {First[TypeTheoryToLean[env, OnlyTerm, "ProofStyle" -> "Tactics"]], StringQ[TypeTheoryToLean[env, OnlyTerm]], First[TypeTheoryToLean[env, MissingTheorem, "ProofStyle" -> "Tactics"]]}
    ]
    ,
    {"MissingRecordedTactics", True, "UnknownConstant"}
    ,
    TestID -> "Tactic-export-needs-an-actual-recorded-proof"
]

If[ MemberQ[First /@ Options[TypeTheoryTheorem], "Tactics"],
    VerificationTest[
        With[{env = TypeTheoryEnvironment[$prelude, {TypeTheoryTheorem[UnsupportedProof, 1 == 1, "equalityReflexivity"[1], "Tactics" -> {TypeTheoryTactic["UnknownBridgeTactic"]}]}]},
            First[TypeTheoryToLean[env, UnsupportedProof, "ProofStyle" -> "Tactics"]]
        ]
        ,
        "UnsupportedTypeTheoryTactic"
        ,
        TestID -> "Tactic-export-rejects-unsupported-records-even-when-the-term-proves-the-goal"
    ]
]

If[ MemberQ[First /@ Options[TypeTheoryTheorem], "Tactics"],
    VerificationTest[
        Block[{goal, steps, result, renamed},
            goal = TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[p, p]], $prelude];
            steps = LeanTacticsToTypeTheory["by intro p h\nassumption", goal];
            result = Fold[Function[{state, step}, step[state]], goal, steps];
            renamed = TypeTheoryEnvironment[$prelude, {TypeTheoryTheorem["namedIdentity", result]}];
            With[{text = TypeTheoryToLean[renamed, "namedIdentity", "ProofStyle" -> "Tactics"]},
                StringQ[text] && StringContainsQ[text, "theorem TypeTheory.namedIdentity "] && StringContainsQ[text, " := by\n  intro p h\n  assumption"]
            ]
        ]
        ,
        True
        ,
        TestID -> "String-named-recorded-theorems-are-exported-as-local-Lean-proofs"
    ]
]

If[ MemberQ[First /@ Options[TypeTheoryTheorem], "Tactics"],
    VerificationTest[
        Block[{file = FileNameJoin[{$TemporaryDirectory, CreateUUID[] <> ".tte"}], restored},
            WithCleanup[
                restored = Import[Export[file, $proved], "TTE"];
                {restored[ZeroLeftIdentity]["Tactics"] === $proof["Tactics"], StringContainsQ[TypeTheoryToLean[restored, ZeroLeftIdentity, "ProofStyle" -> "Tactics"], "case succ k ih =>"]}
                ,
                If[FileExistsQ[file], DeleteFile[file]]
            ]
        ]
        ,
        {True, True}
        ,
        TestID -> "Recorded-induction-exports-from-a-full-TypeTheory-archive"
    ]
]

(* An exact step can close a goal by citing an earlier admitted theorem.
   Compiling the generated module alone would accept that dependency. *)
If[ MemberQ[First /@ Options[TypeTheoryTheorem], "Tactics"],
    VerificationTest[
        Block[{lean = LeanImportString["theorem admitted : True := by sorry"], imported, proof, env},
            WithCleanup[
                imported = LeanToTypeTheory[lean, "admitted"];
                proof = TypeTheoryProof["True", imported, {TypeTheoryTactic["Exact", "admitted"]}];
                env = TypeTheoryEnvironment[imported, {TypeTheoryTheorem[HasAdmission, proof]}];
                {proof["Goals"], First[TypeTheoryToLean[env, HasAdmission, "ProofStyle" -> "Tactics", "LeanEnvironment" -> lean]]}
                ,
                LeanFreeEnvironment[lean]
            ]
        ]
        ,
        {{}, "LeanTacticExportCheck"}
        ,
        TestID -> "Tactic-export-rejects-a-transitive-dependency-on-sorryAx"
    ]
]

(* Lean's Nat.add, Nat.mul, Nat.pow, ... and Boolean operations (leanexport slice), over TypeTheory's library: the types
   are the library's, and a Lean constant is skipped only where the names given say which constant it is *)
VerificationTest[
    Block[{path = FileNameJoin[{Wolfram`LeanLink`Private`$PacletRoot, "Tests", "Fixtures", "natural-operations.wxf"}], base = TypeTheoryEnvironment["NumberTheory"], names, taken, import},
        names = KeyDrop[Wolfram`LeanLink`Private`$preludeLeanNames, {HoldComplete[Plus]}];
        taken = TypeTheoryEnvironment[base, {TypeTheoryDefinition["Nat.add", Function[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, m]]}];
        import = Wolfram`LeanLink`Private`importExportSlice[path, ##]&;
        {
            KeyExistsQ[import[base, names], "Nat.add"],
            First[import[base, Append[names, HoldComplete[Factorial] -> "Nat.mul"]]],
            First[import[taken, names]]
        }
    ]
    ,
    {True, "RepeatedName", "NameCollision"}
    ,
    TestID -> "A-slice-over-a-library-skips-only-the-constants-named"
]

EndTestSection[]
