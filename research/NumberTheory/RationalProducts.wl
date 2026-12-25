(* images in Lean's Rat of natural numbers and of products. Needs IntegerFunctions.wl and RationalConversion.wl in store. *)
proveChain["naturalToRat", ForAll[{Typed[n, NonNegativeIntegers]}, "rationalToLean"["rationalOfInteger"["integerOfNatural"[n]]] == "Rat.ofInt"["Int.ofNat"[n]]], {Typed[n, NonNegativeIntegers]},
    "rationalToLeanOfInteger"["integerOfNatural"[n]], "equalityCongruence"[Function[{Typed[z, "Int"]}, "Rat.ofInt"[z]], "integerToLeanOfNatural"[n]]
];
(* a product whose factors have known images *)
proveChain["productToRat",
    ForAll[{Typed[x, Rationals], Typed[y, Rationals], Typed[u, "Rat"], Typed[v, "Rat"], Typed[f, "rationalToLean"[x] == u], Typed[g, "rationalToLean"[y] == v]},
        "rationalToLean"["rationalMultiplication"[x, y]] == "Rat.mul"[u, v]],
    {Typed[x, Rationals], Typed[y, Rationals], Typed[u, "Rat"], Typed[v, "Rat"], Typed[f, "rationalToLean"[x] == u], Typed[g, "rationalToLean"[y] == v]},
    "rationalToLeanMultiplication"[x, y],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.mul"[z, "rationalToLean"[y]]], f],
    "equalityCongruence"[Function[{Typed[z, "Rat"]}, "Rat.mul"[u, z]], g]
];
