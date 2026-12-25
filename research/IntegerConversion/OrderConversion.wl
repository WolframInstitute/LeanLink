(* TypeTheory's order is an inductive family, as Lean's Nat.le is, but its own *)
prove["lessEqualToLean", ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[a <= b, "Nat.le"[a, b]]],
    Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, a <= b]}, InductiveRecursor[LessEqual][
        Function[{Typed[j, NonNegativeIntegers], Typed[g, a <= j]}, "Nat.le"[a, j]], Construct["Nat.le.refl", a],
        Function[{Typed[j, NonNegativeIntegers], Typed[g, a <= j], Typed[ih, "Nat.le"[a, j]]}, Construct["Nat.le.step", a, j, ih]], h]]
];
prove["lessEqualFromLean", ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies["Nat.le"[a, b], a <= b]],
    Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, "Nat.le"[a, b]]}, InductiveRecursor["Nat.le"][
        Function[{Typed[j, NonNegativeIntegers], Typed[g, "Nat.le"[a, j]]}, a <= j], Construct["lessEqualReflexivity", a],
        Function[{Typed[j, NonNegativeIntegers], Typed[g, "Nat.le"[a, j]], Typed[ih, a <= j]}, Construct["lessEqualStep", a, j, ih]], h]]
];
