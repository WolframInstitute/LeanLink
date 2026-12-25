(* PartitionsP and PartitionsQ are the numbers of Mathlib's Nat.Partition, of all of them and of those into distinct
   parts, and 0 below 0. Needs MoreFunctions.wl in store. *)
prove["partitionsPMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, PartitionsP[n] == "TypeTheory.partitionCount"[n]], "TypeTheory.partitionsP_eq"];
prove["partitionsQMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, PartitionsQ[n] == "TypeTheory.distinctPartitionCount"[n]], "TypeTheory.partitionsQ_eq"];
prove["integerPartitionsPMathlib", ForAll[{Typed[x, Integers]}, PartitionsP[x] == "TypeTheory.integerPartitionCount"["integerToLean"[x]]],
    Function[{Typed[x, Integers]}, "naturalDecision"["integerLessEqualDecidable"["integerAddition"[x, "integerOfNatural"[1]], "integerOfNatural"[0]], 0, PartitionsP["integerAbsoluteNatural"[x]], "TypeTheory.integerPartitionCount"["integerToLean"[x]],
        Function[{Typed[h, "integerLess"[x, "integerOfNatural"[0]]]}, "TypeTheory.integerPartitionCount_negative"["integerToLean"[x], "forward"["lessZeroToLean"[x], h]]],
        Function[{Typed[h, Not["integerLess"[x, "integerOfNatural"[0]]]]}, "equalityTransitivity"["equalityTransitivity"["partitionsPMathlib"["integerAbsoluteNatural"[x]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.partitionCount"[z]], "absoluteMathlib"[x]]], "TypeTheory.integerPartitionCount_nonnegative"["integerToLean"[x], "contraposition"["lessZeroToLean"[x], h]]]]]]
];
prove["integerPartitionsQMathlib", ForAll[{Typed[x, Integers]}, PartitionsQ[x] == "TypeTheory.integerDistinctPartitionCount"["integerToLean"[x]]],
    Function[{Typed[x, Integers]}, "naturalDecision"["integerLessEqualDecidable"["integerAddition"[x, "integerOfNatural"[1]], "integerOfNatural"[0]], 0, PartitionsQ["integerAbsoluteNatural"[x]], "TypeTheory.integerDistinctPartitionCount"["integerToLean"[x]],
        Function[{Typed[h, "integerLess"[x, "integerOfNatural"[0]]]}, "TypeTheory.integerDistinctPartitionCount_negative"["integerToLean"[x], "forward"["lessZeroToLean"[x], h]]],
        Function[{Typed[h, Not["integerLess"[x, "integerOfNatural"[0]]]]}, "equalityTransitivity"["equalityTransitivity"["partitionsQMathlib"["integerAbsoluteNatural"[x]], "equalityCongruence"[Function[{Typed[z, NonNegativeIntegers]}, "TypeTheory.distinctPartitionCount"[z]], "absoluteMathlib"[x]]], "TypeTheory.integerDistinctPartitionCount_nonnegative"["integerToLean"[x], "contraposition"["lessZeroToLean"[x], h]]]]]]
];
