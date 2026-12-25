(* wolframscript -f Factors.wls slice.wxf : PureMath's AlmostPrimeQ, AlmostPrimes, SmoothNumberQ, RoughNumberQ,
   PowerSmoothNumberQ, PowerfulNumberQ, RadicalInteger, FermatPrimeQ and PierpontPrimeQ, as TypeTheory reads their
   definitions, are Mathlib's Nat.IsAtMostAlmostPrime, the list of its numbers up to n, Nat.smoothNumbers (whose bound is
   strict), conditions on Mathlib's prime divisors and factorization, its radical, the primes among its Fermat numbers, and
   the primes 2^a 3^b + 1, for all arguments PureMath's definitions take. The slice has the theorems Factors.roots.txt
   names. PUREMATH_DIR names PureMath's paclet folder, at e1b59ab17. *)
research = ParentDirectory[DirectoryName[$InputFileName]];
Get[FileNameJoin[{research, "BridgeChecks.wl"}]];
PacletDirectoryLoad[Environment["PUREMATH_DIR"]]; Block[{$AllowInternet = False}, Needs["WolframInstitute`PureMath`"]];
store = importStore[Last[$ScriptCommandLine]];
native["IntegerConversion/IntegerConversion.wl"];
Scan[native["NumberTheory/" <> #]&, {"NaturalFunctions.wl", "IntegerFunctions.wl", "PrimeFactors.wl"}];
Get[FileNameJoin[{research, "PureMathBridge", "Factors.wl"}]];

refuse["almostPrimeOneMore", ForAll[{Typed[n, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i >= 2]]], Typed[k, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]}, Equivalent[AlmostPrimeQ[n, k], "Nat.IsAtMostAlmostPrime"[k[["element"]] + 1, n[["element"]]]]], "almostPrimeMathlib"];
refuse["almostPrimesOneMore", ForAll[{Typed[n, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i >= 2]]], Typed[k, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]}, AlmostPrimes[n, k] == "PureMath.almostPrimes"[n[["element"]] + 1, k[["element"]]]], "almostPrimesMathlib"];
refuse["smoothNumberOneMore", ForAll[{Typed[n, NonNegativeIntegers], Typed[b, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]}, Equivalent[SmoothNumberQ[n, b], "PureMath.Smooth"[n, b[["element"]] + 1]]], "smoothNumberMathlib"];
refuse["roughNumberOneMore", ForAll[{Typed[n, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]], Typed[b, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]}, Equivalent[RoughNumberQ[n, b], "PureMath.Rough"[n[["element"]], b[["element"]] + 1]]], "roughNumberMathlib"];
refuse["powerSmoothIsNotSmooth", ForAll[{Typed[n, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]], Typed[b, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]}, Equivalent[PowerSmoothNumberQ[n, b], "PureMath.Smooth"[n[["element"]], b[["element"]]]]], "powerSmoothNumberMathlib"];
refuse["powerfulIsNotPowerSmooth", ForAll[{Typed[n, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]}, Equivalent[PowerfulNumberQ[n], "PureMath.PowerSmooth"[n[["element"]], 2]]], "powerfulNumberMathlib"];
refuse["radicalOneMore", ForAll[{Typed[n, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]}, RadicalInteger[n] == "PureMath.radical"[n[["element"]] + 1]], "radicalIntegerMathlib"];
refuse["fermatIsNotPierpont", ForAll[{Typed[p, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]}, Equivalent[FermatPrimeQ[p], "PureMath.PierpontPrime"[p[["element"]]]]], "fermatPrimeMathlib"];
refuse["pierpontIsNotFermat", ForAll[{Typed[p, Subtype[Function[{Typed[i, NonNegativeIntegers]}, i > 0]]]}, Equivalent[PierpontPrimeQ[p], "PureMath.FermatPrime"[p[["element"]]]]], "pierpontPrimeMathlib"];
finish[]
