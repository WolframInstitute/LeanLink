(* ::Package:: *)

(* TypeTheoryBridge.wl -- the entry points of the bridge between Lean and the WolframInstitute/TypeTheory
   proof engine, a Calculus of Inductive Constructions kernel written in the Wolfram Language.

   LeanLink loads this file with the rest of the package, but the bridge itself, TypeTheoryTranslation.wl,
   is read on the first call of LeanToTypeTheory or TypeTheoryToLean, together with TypeTheory, so that
   loading LeanLink neither needs TypeTheory nor pays for building its prelude. *)

BeginPackage["Wolfram`LeanLink`"];

LeanToTypeTheory::usage = "LeanToTypeTheory[env, name] imports the Lean constant name from the LeanEnvironment env, with every constant it depends on, into a TypeTheoryEnvironment, where TypeTheory's kernel checks each declaration again.\nLeanToTypeTheory[env, {name1, name2, ...}] imports several constants.\nLeanToTypeTheory[term] imports the constant of the LeanTerm term.\nLeanToTypeTheory[env, name, \"ProofStyle\" -> \"Tactics\"] replays the tactic proof of the named theorem.\nLeanToTypeTheory[env, name, \"ProofStyle\" -> \"Goal\"] opens the statement as a TypeTheoryProof without importing its proof.\nLeanToTypeTheory[state] checks a live LeanState's recorded assignments and gives a TypeTheoryProof with the remaining goals.\nLeanToTypeTheory[object] checks the derived equations of an equational ProofObject."

LeanTacticsToTypeTheory::usage = "LeanTacticsToTypeTheory[source, proof] translates a supported sequence of Lean tactics and returns the TypeTheoryTactic list after replay closes the TypeTheoryProof proof.\nLeanTacticsToTypeTheory[File[path], {first, last}, proof] reads the specified lines of a Lean source file.\nLeanTacticsToTypeTheory[term, proof] reads the authored by proof of a LeanTerm.\nLeanTacticsToTypeTheory[env, name] gives the tactics checked by LeanTacticReplay[env, name].\nLeanTacticsToTypeTheory[state] gives the TypeTheory tactics checked while transferring a live LeanState.\nLeanTacticsToTypeTheory[object] gives the checked tactics of the final goal of an equational ProofObject."

LeanTacticReplay::usage = "LeanTacticReplay[proof, script] checks a Lean by block against the fresh TypeTheoryProof proof and returns the checked proof, tactics, environment and Lean source.\nLeanTacticReplay[proof, LeanTactic[commands]] checks a sequence of Lean tactics, such as the commands from state[\"Tactics\"].\nLeanTacticReplay[state] checks a completed LeanState's commands as a new proof of its statement.\nLeanTacticReplay[env, name] checks the assignments of a Lean tactic proof in TypeTheory and gives its proof, recorded tactics, checked environment and source trace.\nLeanTacticReplay[env, {name1, name2, ...}] checks several theorems together.\nLeanTacticReplay[env, All] checks the visible theorem tactic proofs of the directly imported modules.\nLeanTacticReplay[term] checks the tactic proof of a LeanTerm.\nLeanTacticReplay[proof] checks the derived equations of an equational ProofObject in Lean and TypeTheory and gives the links to the original proof steps."

TypeTheoryToLean::usage = "TypeTheoryToLean[env, name] gives Lean source declaring the constant name of the TypeTheoryEnvironment env, with every constant it depends on that Lean does not have, for LeanImportString to compile and Lean's kernel to check.\nTypeTheoryToLean[env, {name1, name2, ...}] gives the source for several constants.\nTypeTheoryToLean[env, names, \"ProofStyle\" -> \"Tactics\"] renders supported recorded tactics and checks the resulting source in Lean. Give \"LeanEnvironment\" -> lean to inherit a Lean environment's imports.\nTypeTheoryToLean[env, object] rechecks an equational ProofObject against its recorded declarations and gives the Lean source."

$LeanNotation::usage = "$LeanNotation gives whether terms imported from Lean with LeanToTypeTheory are displayed in Wolfram Language notation, a mod b == 0 for \"Eq\"[\"HMod.hMod\"[a, b], \"OfNat.ofNat\"[0]]; True by default."

Begin["`Private`"];

Options[TypeTheoryToLean] = {"ProofStyle" -> "Terms", "LeanEnvironment" -> None}

Options[LeanTacticReplay] = {"Environment" -> Automatic, "Trace" -> Automatic, "ModuleSetup" -> None, "NamedTactics" -> False, Method -> Automatic}

$typeTheoryTranslationFile = FileNameJoin[{DirectoryName[$InputFileName], "TypeTheoryTranslation.wl"}]

LeanToTypeTheory[arguments___] := withTypeTheoryBridge[LeanToTypeTheory[arguments]]

TypeTheoryToLean[arguments___] := withTypeTheoryBridge[TypeTheoryToLean[arguments]]

LeanTacticsToTypeTheory[arguments___] := withTypeTheoryBridge[LeanTacticsToTypeTheory[arguments]]

LeanTacticReplay[arguments___] := withTypeTheoryBridge[LeanTacticReplay[arguments]]

(* Leave TypeTheory unloaded until a real proof is supplied. *)
leanLinkProofQ[head_Symbol[_Association]] := Context[head] === "WolframInstitute`TypeTheory`" && SymbolName[head] === "TypeTheoryProof"

leanLinkProofQ[_] := False

LeanTacticTrace[proof_ ? leanLinkProofQ] := withTypeTheoryBridge[recordedProofTrace[proof]]

leanLinkEnvironmentQ[head_Symbol[_Symbol]] := Context[head] === "WolframInstitute`TypeTheory`" && SymbolName[head] === "TypeTheoryEnvironment"

leanLinkEnvironmentQ[_] := False

LeanTacticTrace[env_ ? leanLinkEnvironmentQ, name_] := withTypeTheoryBridge[recordedProofTrace[env, name]]

LeanTactic /: LeanTactic[tag_String, args___][proof_ ? leanLinkProofQ, opts___Rule] := withTypeTheoryBridge[applyLeanStep[proof, LeanTactic[tag, args], opts]]

LeanTactic /: LeanTactic[steps_List][proof_ ? leanLinkProofQ, opts___Rule] := withTypeTheoryBridge[applyLeanSteps[proof, steps, opts]]

(* The translation file replaces these definitions, so the call is made again once it is read. *)

SetAttributes[withTypeTheoryBridge, HoldFirst]

withTypeTheoryBridge[call_] := If[ TrueQ[loadTypeTheoryBridge[]],
    call
    ,
    Failure[
        "TypeTheoryMissing"
        ,
        <|
            "MessageTemplate" -> "The bridge needs the paclet WolframInstitute/TypeTheory. Install it with `1`.",
            "MessageParameters" -> {"PacletInstall[ResourceObject[\"https://www.wolframcloud.com/obj/wolframinstitute/DeployedResources/Paclet/WolframInstitute/TypeTheory\"]]"}
        |>
    ]
]

(* TypeTheory goes on $ContextPath, since the bridge's results are TypeTheory objects *)

(* LeanTactic stays in LeanLink even after the typed overload is live.
   Reloading the translation on every call would discard earlier steps. *)
$typeTheoryBridgeLoaded = False

loadTypeTheoryBridge[] := TrueQ[$typeTheoryBridgeLoaded] || If[ PacletFind["WolframInstitute/TypeTheory"] === {},
    False
    ,
    Needs["WolframInstitute`TypeTheory`"];
    If[Get[$typeTheoryTranslationFile] === $Failed, False, $typeTheoryBridgeLoaded = True]
]

End[];

EndPackage[];
