(* an If on a decision is u if both of its values are: for a natural number and for a list of them *)
prove["naturalDecision",
    ForAll[{TypedImplicit[p, TypeUniverse[0]], Typed[d, Decidable[p]], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[u, NonNegativeIntegers]},
        Implies[Implies[p, a == u], Implies[Implies[Not[p], b == u], Construct[If, NonNegativeIntegers, p, d, a, b] == u]]],
    Function[{TypedImplicit[p, TypeUniverse[0]], Typed[d, Decidable[p]], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[u, NonNegativeIntegers], Typed[f, Implies[p, a == u]], Typed[g, Implies[Not[p], b == u]]},
        InductiveRecursor[Decidable][Function[{Typed[e, Decidable[p]]}, Construct[If, NonNegativeIntegers, p, e, a, b] == u],
            Function[{Typed[h, Not[p]]}, g[h]], Function[{Typed[h, p]}, f[h]], d]]
];
prove["listDecision",
    ForAll[{TypedImplicit[p, TypeUniverse[0]], Typed[d, Decidable[p]], Typed[a, {NonNegativeIntegers}], Typed[b, {NonNegativeIntegers}], Typed[u, {NonNegativeIntegers}]},
        Implies[Implies[p, a == u], Implies[Implies[Not[p], b == u], Construct[If, {NonNegativeIntegers}, p, d, a, b] == u]]],
    Function[{TypedImplicit[p, TypeUniverse[0]], Typed[d, Decidable[p]], Typed[a, {NonNegativeIntegers}], Typed[b, {NonNegativeIntegers}], Typed[u, {NonNegativeIntegers}], Typed[f, Implies[p, a == u]], Typed[g, Implies[Not[p], b == u]]},
        InductiveRecursor[Decidable][Function[{Typed[e, Decidable[p]]}, Construct[If, {NonNegativeIntegers}, p, e, a, b] == u],
            Function[{Typed[h, Not[p]]}, g[h]], Function[{Typed[h, p]}, f[h]], d]]
];
