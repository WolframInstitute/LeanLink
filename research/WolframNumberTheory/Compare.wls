(* wolframscript -f Compare.wls values.txt: the wrappers' values of Values.lean against the Wolfram kernel's.
   agree: the same value; differ: Wolfram has another value; undefined: Wolfram has none there *)
lines = Select[StringSplit[Import[Last[$ScriptCommandLine], "Text"], "\n"], StringContainsQ[" -> "]];
rows = Map[
    Function[line, With[{parts = StringSplit[line, " -> "]},
        With[{held = ToExpression[First[parts], InputForm, HoldComplete], lean = ToExpression[Last[parts]]},
            With[{wl = Quiet[ReleaseHold[held]], head = Extract[held, {1, 0}, HoldComplete]},
                {ToString[Extract[held, {1, 0}]], First[parts], lean, ToString[wl, InputForm], Which[wl === lean, "agree", ! FreeQ[wl, Extract[held, {1, 0}]] || ! FreeQ[wl, Infinity | ComplexInfinity | Indeterminate | $Failed], "undefined", True, "differ"]}
            ]
        ]
    ]]
    ,
    lines
];
Print[Length[rows], " points: ", Counts[rows[[All, 5]]]];
KeyValueMap[
    Function[{name, group}, With[{c = Counts[group[[All, 5]]], bad = Select[group, Last[#] =!= "agree"&]},
        Print[StringPadRight[name, 24], c, If[bad === {}, "", "  e.g. " <> StringRiffle[Map[#[[2]] <> ": Lean " <> ToString[#[[3]], InputForm] <> ", WL " <> StringTake[#[[4]], UpTo[60]]&, Join[Take[Select[bad, Last[#] === "differ"&], UpTo[3]], Take[Select[bad, Last[#] === "undefined"&], UpTo[2]]]], "; "]]]
    ]],
    GroupBy[rows, First]
]
