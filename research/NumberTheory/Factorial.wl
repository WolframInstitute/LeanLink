(* Factorial is Mathlib's Nat.factorial *)
prove["factorialMathlib", ForAll[{Typed[n, NonNegativeIntegers]}, Factorial[n] == "Nat.factorial"[n]],
    Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
        Function[{Typed[i, NonNegativeIntegers]}, Factorial[i] == "Nat.factorial"[i]],
        "equalityReflexivity"[1],
        Function[{Typed[j, NonNegativeIntegers], Typed[h, Factorial[j] == "Nat.factorial"[j]]}, "equalityCongruence"[Function[{Typed[x, NonNegativeIntegers]}, (j + 1) x], h]],
        n
    ]]
];
