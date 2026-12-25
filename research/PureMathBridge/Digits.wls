(* wolframscript -f Digits.wls slice.wxf : PureMath's TruncatedLog, CeilingLog, DigitalRoot, HarshadNumberQ and
   SurjectionCount, as TypeTheory reads their definitions, are Mathlib's Nat.log and Nat.clog (which take the base first), what
   repeated sums of digits come to, divisibility by the sum of the digits, and the number of surjective functions, for all
   arguments PureMath's definitions take. DigitalRoot and SurjectionCount are first proved equal to formulas, in theorems
   of their own. The slice has the theorems Digits.roots.txt names. PUREMATH_DIR names PureMath's paclet folder, at e1b59ab17. *)
research = ParentDirectory[DirectoryName[$InputFileName]];
Get[FileNameJoin[{research, "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
store = importStore[Last[$ScriptCommandLine]];
Scan[native["NumberTheory/" <> #]&, {"NaturalFunctions.wl", "Decisions.wl", "DigitSums.wl"}];

(* === for every base, before a definition is read: DigitalRoot and HarshadNumberQ have two arities, one store each === *)
prove["digitalRootAt", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, If[n == 0 && b >= 2, 0, 1 + Mod[Subtract[n, 1], Subtract[b, 1]]] == "PureMath.digitalRootFormula"[n, b]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, "naturalDecision"[Construct["andDecidable", n == 0, b >= 2, "naturalNumberEqualityDecidable"[n, 0], "lessEqualDecidable"[2, b]], 0, 1 + Mod[Subtract[n, 1], Subtract[b, 1]], "PureMath.digitalRootFormula"[n, b],
        Function[{Typed[c, n == 0 && b >= 2]}, "PureMath.digitalRoot_zero"[n, b, InductiveRecursor[And][Function[{Typed[w, n == 0 && b >= 2]}, n == 0], Function[{Typed[e, n == 0], Typed[l, b >= 2]}, e], c]]],
        Function[{Typed[c, Not[n == 0 && b >= 2]]}, "PureMath.digitalRoot_positive"[n, b, Function[{Typed[e, n == 0]}, c["andIntroduction"[e, h]]]]]]]
];
prove["harshadAt", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, Equivalent[Divisible[n, DigitSum[n, b]], "PureMath.Harshad"[n, b]]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, 2 <= b]}, Construct["equalitySubstitution", NonNegativeIntegers,
        Function[{Typed[z, NonNegativeIntegers]}, Equivalent[Divisible[n, DigitSum[n, b]], Construct["Dvd.dvd", NonNegativeIntegers, "Nat.instDvd", z, n]]],
        DigitSum[n, b], "TypeTheory.digitSum"[n, b], "digitSumInBaseMathlib"[n, b, h], "divisibleMathlib"[n, DigitSum[n, b]]]]
];
native["NumberTheory/Factorial.wl", {"factorialMathlib"}];
common = store;

With[{base = Unevaluated[Subtype[Function[{Typed[i, NonNegativeIntegers]}, i >= 2]]], positive = Unevaluated[Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]], fromOne = Unevaluated[Subtype[Function[{Typed[i, NonNegativeIntegers]}, i >= 1]]]},
(* === two arguments === *)
store = Fold[readStore[#1, TypeTheoryFormalize[#2, #1, "Arity" -> 2]]&, common, Unevaluated[{TruncatedLog, CeilingLog, DigitalRoot, HarshadNumberQ, SurjectionCount}]];
prove["truncatedLogMathlib", ForAll[{Typed[n, fromOne], Typed[b, base]}, TruncatedLog[n, b] == "Nat.log"[b[["element"]], n[["element"]]]],
    Function[{Typed[n, fromOne], Typed[b, base]}, "equalityTransitivity"[
        "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, Subtract[z, 1]], "integerLengthMathlib"[n[["element"]], b[["element"]], b[["proof"]]]],
        "PureMath.length_pred"[n[["element"]], b[["element"]], "lessEqualToLean"[1, n[["element"]], n[["proof"]]], "lessEqualToLean"[2, b[["element"]], b[["proof"]]]]]]
];
prove["ceilingLogMathlib", ForAll[{Typed[n, fromOne], Typed[b, base]}, CeilingLog[n, b] == "Nat.clog"[b[["element"]], n[["element"]]]],
    Function[{Typed[n, fromOne], Typed[b, base]}, "naturalDecision"["naturalNumberEqualityDecidable"[b[["element"]]^TruncatedLog[n, b], n[["element"]]], TruncatedLog[n, b], TruncatedLog[n, b] + 1, "Nat.clog"[b[["element"]], n[["element"]]],
        Function[{Typed[h, b[["element"]]^TruncatedLog[n, b] == n[["element"]]]}, "PureMath.ceilingLog_exact"[n[["element"]], b[["element"]], TruncatedLog[n, b], "lessEqualToLean"[2, b[["element"]], b[["proof"]]], h]],
        Function[{Typed[h, Not[b[["element"]]^TruncatedLog[n, b] == n[["element"]]]]}, "PureMath.ceilingLog_above"[n[["element"]], b[["element"]], TruncatedLog[n, b], "lessEqualToLean"[1, n[["element"]], n[["proof"]]],
            "lessEqualToLean"[2, b[["element"]], b[["proof"]]], "truncatedLogMathlib"[n, b], h]]]]
];
prove["digitalRootInBaseFormula", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, base]}, DigitalRoot[n, b] == "PureMath.digitalRootFormula"[n, b[["element"]]]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, base]}, "digitalRootAt"[n, b[["element"]], b[["proof"]]]]
];
prove["digitalRootInBaseMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, base]}, DigitalRoot[n, b] == "PureMath.digitalRoot"[n, b[["element"]]]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, base]}, "equalityTransitivity"["digitalRootInBaseFormula"[n, b], "PureMath.digitalRoot_eq"[n, b[["element"]], "lessEqualToLean"[2, b[["element"]], b[["proof"]]]]]]
];
(* it is one digit, and its own sum of digits: the repeated sums have ended there *)
prove["digitalRootIsDigit", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, base]}, DigitalRoot[n, b] < b[["element"]]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, base]}, "lessEqualFromLean"[DigitalRoot[n, b] + 1, b[["element"]], Construct["equalitySubstitution", NonNegativeIntegers, Function[{Typed[z, NonNegativeIntegers]}, "Nat.le"[z + 1, b[["element"]]]],
        "PureMath.digitalRoot"[n, b[["element"]]], DigitalRoot[n, b], "equalitySymmetry"["digitalRootInBaseMathlib"[n, b]],
        "PureMath.digitalRoot_digit"[n, b[["element"]], "lessEqualToLean"[2, b[["element"]], b[["proof"]]]]]]]
];
prove["digitalRootIsFixed", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, base]}, DigitSum[DigitalRoot[n, b], b[["element"]]] == DigitalRoot[n, b]],
    Function[{Typed[n, NonNegativeIntegers], Typed[b, base]}, "equalityTransitivity"["digitSumInBaseMathlib"[DigitalRoot[n, b], b[["element"]], b[["proof"]]], "equalityTransitivity"[
        "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.digitSum"[z, b[["element"]]]], "digitalRootInBaseMathlib"[n, b]], "equalityTransitivity"[
        "PureMath.digitalRoot_fixed"[n, b[["element"]], "lessEqualToLean"[2, b[["element"]], b[["proof"]]]], "equalitySymmetry"["digitalRootInBaseMathlib"[n, b]]]]]]
];
prove["harshadInBaseMathlib", ForAll[{Typed[n, positive], Typed[b, base]}, Equivalent[HarshadNumberQ[n, b], "PureMath.Harshad"[n[["element"]], b[["element"]]]]],
    Function[{Typed[n, positive], Typed[b, base]}, "harshadAt"[n[["element"]], b[["element"]], b[["proof"]]]]
];
prove["surjectionCountFormula", ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, SurjectionCount[n, k] == "PureMath.surjectionFormula"[n, k]],
    Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, "equalityTransitivity"["equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, z StirlingS2[n, k]], "factorialMathlib"[k]],
        "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "Nat.factorial"[k] z], "stirlingS2Mathlib"[n, k]]]]
];
prove["surjectionCountMathlib", ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, SurjectionCount[n, k] == "PureMath.surjections"[n, k]],
    Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, "equalityTransitivity"["surjectionCountFormula"[n, k], "PureMath.surjections_eq"[n, k]]]
];
refuse["truncatedLogOtherOrder", ForAll[{Typed[n, fromOne], Typed[b, base]}, TruncatedLog[n, b] == "Nat.log"[n[["element"]], b[["element"]]]], "truncatedLogMathlib"];
refuse["ceilingLogIsNotTruncated", ForAll[{Typed[n, fromOne], Typed[b, base]}, CeilingLog[n, b] == "Nat.log"[b[["element"]], n[["element"]]]], "ceilingLogMathlib"];
refuse["digitalRootIsNotDigitSum", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, base]}, DigitalRoot[n, b] == "TypeTheory.digitSum"[n, b[["element"]]]], "digitalRootInBaseMathlib"];
refuse["harshadOtherOrder", ForAll[{Typed[n, positive], Typed[b, base]}, Equivalent[HarshadNumberQ[n, b], "PureMath.Harshad"[b[["element"]], n[["element"]]]]], "harshadInBaseMathlib"];
refuse["surjectionCountOtherOrder", ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, SurjectionCount[n, k] == "PureMath.surjections"[k, n]], "surjectionCountMathlib"];

(* === one argument: base 10 === *)
store = Fold[readStore[#1, TypeTheoryFormalize[#2, #1, "Arity" -> 1]]&, common, Unevaluated[{DigitalRoot, HarshadNumberQ}]];
prove["digitalRootFormula", ForAll[{Typed[n, NonNegativeIntegers]}, DigitalRoot[n] == "PureMath.digitalRootFormula"[n, 10]], Function[{Typed[n, NonNegativeIntegers]}, "digitalRootAt"[n, 10, "twoLessTen"]]];
prove["digitalRootMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, DigitalRoot[n] == "PureMath.digitalRoot"[n, 10]],
    Function[{Typed[n, NonNegativeIntegers]}, "equalityTransitivity"["digitalRootFormula"[n], "PureMath.digitalRoot_eq"[n, 10, "TypeTheory.two_le_ten"]]]
];
prove["harshadMathlib", ForAll[{Typed[n, positive]}, Equivalent[HarshadNumberQ[n], "PureMath.Harshad"[n[["element"]], 10]]],
    Function[{Typed[n, positive]}, "harshadAt"[n[["element"]], 10, "twoLessTen"]]
];
refuse["digitalRootInBaseNine", ForAll[{Typed[n, NonNegativeIntegers]}, DigitalRoot[n] == "PureMath.digitalRoot"[n, 9]], "digitalRootMathlib"];
refuse["harshadInBaseNine", ForAll[{Typed[n, positive]}, Equivalent[HarshadNumberQ[n], "PureMath.Harshad"[n[["element"]], 9]]], "harshadMathlib"]
];
finish[]
