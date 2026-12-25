# TypeTheory's NumberTheory against Mathlib

Each definition of TypeTheory's `"NumberTheory"` library is to be proved equal, or for a proposition equivalent, to its
Mathlib counterpart, for all arguments. The library keeps its own definitions, which compute; the theorems say what they mean.

| File | What it has |
| --- | --- |
| `ledger.csv` | one row per definition: the function, its type, the Mathlib counterpart and the theorem. An empty row is open |
| `NaturalFunctions.lean`, `.wl` | functions of natural numbers |
| `IntegerFunctions.lean`, `.wl` | functions of integers: `Quotient` is `Int.fdiv`, `Mod` is `Int.fmod`, and what is made of them |
| `JacobiSymbol.lean`, `.wl` | `JacobiSymbol` at odd moduli |
| `RationalFunctions.lean`, `.wl` | `Floor`, `Ceiling`, `Numerator` and `Denominator` |
| `PrimeFactors.lean`, `.wl` | `PrimePi`, `PrimeNu`, `PrimeOmega`, `SquareFreeQ`, `PrimePowerQ`, `MoebiusMu` and `LiouvilleLambda` |
| `CountingFunctions.lean`, `.wl` | `IntegerLength`, `BitLength`, `IntegerExponent`, `StirlingS1` and `LucasL` |
| `RationalRounding.lean`, `.wl` | the order of rationals, `IntegerPart`, `FractionalPart`, `Round`, `Abs`, `Sign` and `HarmonicNumber` |
| `IntegerExtensions.lean`, `.wl` | `Fibonacci`, `LucasL`, `BitLength`, `PolygonalNumber` and others at the integers |
| `Searches.lean`, `.wl` | `NextPrime`, `Prime`, `ModularInverse` and `MultiplicativeOrder` |
| `BitFunctions.lean`, `.wl` | `BitAnd`, `BitGet`, `BitShiftRight` and the other functions of bits |
| `IntegerCounting.lean`, `.wl` | `Binomial`, `CatalanNumber`, `Hyperfactorial` and `FactorialPower` at the integers, `BellB` and `CarmichaelLambda` |
| `DigitFunctions.lean`, `.wl` | `IntegerDigits`, `FromDigits`, `DigitCount` and others of digits, `Divisors` and `DivisorSum` |
| `MoreFunctions.lean`, `.wl` | digits that are integers, `NextPrime[x, k]`, and the Fibonacci and Lucas polynomials |
| `Partitions.lean`, `.wl` | `PartitionsP` and `PartitionsQ`, the counts of `Nat.Partition` |
| `Factorizations.lean`, `.wl` | `FactorInteger`, `FiniteAbelianGroupCount` and `PrimitiveRootList` |
| `ListProducts.lean`, `.wl` | `NumberCompose`, `Multinomial`, `NumberExpand`, and `FactorialPower` at the rationals |
| `Bernoulli.lean`, `.wl` | `BernoulliB`, the numbers and the polynomials |
| `SquareSums.lean`, `.wl` | `SquaresR`, the count of tuples of integers |
| `SignedLists.lean`, `.wl` | `NumberExpand`, `NumberCompose` and `Multinomial` of integers, and `ExtendedGCD` |
| `SolutionLists.lean`, `.wl` | `IntegerPartitions`, `FrobeniusSolve` and `PowersRepresentations`, as the sorted lists of all solutions |
| `ContinuedFractions.lean`, `.wl` | `ContinuedFraction`, `Convergents` and `FromContinuedFraction` |
| `Decompositions.lean`, `.wl` | `NumberDecompose`, `NumberExpand` of a rational and `FactorInteger` of an integer |
| `Sequences.lean`, `.wl` | `FareySequence`, `PrimitiveRoot` from a bound and `ChineseRemainder` |
| `PrimitiveRoots.lean`, `.wl` | `PrimitiveRoot`: a primitive root below n where there is one, and 0 otherwise |
| `EulerNumbers.lean`, `.wl` | `EulerE`: n! times the coefficients of 2 / (exp X + exp (-X)) |
| `Kronecker.lean`, `.wl` | `JacobiSymbol` and `KroneckerSymbol` at every pair of integers |
| `Tau.lean`, `RamanujanTau.wl`, `RamanujanTau.wls`, `RamanujanTau.roots.txt` | `RamanujanTau`: the q-expansion of the discriminant form; a run and a slice of its own, since it needs modular forms |
| `Decisions.wl`, `DigitSums.wl`, `RationalProducts.wl`, `PrimeExponents.wl` | lemmas that `../PureMathBridge` uses too |
| `Factorial.wl` | `Factorial` |
| `Files.wl` | the `.wl` files, in the order they need each other |
| `All.lean` | imports the Lean files, for the slice |
| `NumberTheory.wls` | the run: all of the theorems, and false statements that must be refused |
| `roots.txt` | the Lean theorems the slice is made of |

The Lean files transcribe TypeTheory's recursions and prove the transcriptions equal to Mathlib's functions. That a
transcription is right is not assumed: TypeTheory's kernel accepts the theorem for its own definition only where that
unfolds to the transcription, or where the two are proved equal first, as for `GCD`.

    cd research; DEPENDS="IntegerConversion/IntegerConversion NumberTheory/NaturalFunctions NumberTheory/IntegerFunctions NumberTheory/JacobiSymbol \
        IntegerConversion/RationalConversion NumberTheory/RationalFunctions \
        NumberTheory/PrimeFactors \
        NumberTheory/CountingFunctions NumberTheory/RationalRounding NumberTheory/IntegerExtensions \
        NumberTheory/Searches NumberTheory/BitFunctions NumberTheory/IntegerCounting NumberTheory/DigitFunctions \
        NumberTheory/MoreFunctions NumberTheory/Partitions NumberTheory/Factorizations NumberTheory/ListProducts \
        NumberTheory/Bernoulli NumberTheory/SquareSums NumberTheory/SignedLists \
        NumberTheory/SolutionLists NumberTheory/ContinuedFractions \
        NumberTheory/Decompositions NumberTheory/Sequences \
        NumberTheory/PrimitiveRoots NumberTheory/EulerNumbers NumberTheory/Kronecker" LEANEXPORT=... ./export.sh NumberTheory All OUT "$(paste -sd, NumberTheory/roots.txt)"
    wolframscript -f NumberTheory/NumberTheory.wls conditional OUT-statements.wxf   # seconds, not a proof
    wolframscript -f NumberTheory/NumberTheory.wls OUT-full.wxf                     # every Lean proof; needs the compiled kernel

For `RamanujanTau`, `DEPENDS` ends with `NumberTheory/CountingFunctions`, the module is `Tau` and the roots are those of
`RamanujanTau.roots.txt`.

Each of the 213 definitions has a theorem that has passed with every Lean proof, 210 in `NumberTheory.wls`, 2 in
`RamanujanTau.wls`, and `Factorial`, when its theorem was still in `../PureMathBridge/Triangles.wls`. The full slice of the first has 51,387 constants, most of them for quadratic reciprocity; its log counts
52,254 checked over TypeTheory's library, in 35 minutes on Linux x86-64. That of the second has 65,602 constants, 66,469
checked in 14 minutes with 5.3 GB of memory. The conditions some theorems have are in `ledger.csv`, whose rows are filled
only after a run on the full slice. A Lean proof by `decide +kernel` can be out of reach here: TypeTheory's kernel did not
finish computing `bernoulli 12` that way.

An integer argument or value is compared through `integerToLean`, and a rational one through `rationalToLean`, the isomorphisms of `../IntegerConversion`. `Even`, `Odd`,
`Prime` and `IsCoprime` of `Int`, and `ArithmeticFunction.sigma`, are used through one-line definitions in the Lean files.

`JacobiSymbol` is Kronecker's symbol in Wolfram and here, and Mathlib has none. At an odd modulus the theorem is about
Mathlib's `jacobiSym`. At every modulus it is about `kronecker` of `Kronecker.lean`, composed of `ZMod.χ₈` for the factors 2,
`jacobiSym` for the odd part and a sign, and proved in Lean to be `jacobiSym` at positive odd moduli, `ZMod.χ₈` at 2, and
multiplicative in the modulus.

Where Wolfram and the library differ, as found by comparing values:

- `FromContinuedFraction[{}]` and `Convergents[{}]` are `Infinity` and `{Infinity}` in Wolfram, 0 and `{}` here, and a zero
  denominator, as in `FromContinuedFraction[{2, 0}]`, gives `ComplexInfinity` there and 0 here.
- `Convergents` of a list of rational terms can hold unreduced fractions in Wolfram, 3/6 for 1/2; the values agree.
- `PrimitiveRoot[n]` has no value in Wolfram where there is no primitive root, and is 0 here.
- `NextPrime[x, 0]` has no value in Wolfram unless x is prime, and is x here.
- `FactorialPower[0, 0, 0]` is `Indeterminate` in Wolfram, and 1 here.
- `DigitSum[-16, 2, -4]` is 1 in Wolfram 15.0, though `DigitSum[16, 2, -4]` is 0. It is 0 here.
- `Prime[0]`, `Divisors[0]` and a `ModularInverse` that does not exist have no value in Wolfram. Here they are 1, `{}` and 0.
- `FactorialPower[x, k, h]` at a rational x with a negative k is `ComplexInfinity` in Wolfram where a factor is 0, as
  `FactorialPower[-1, -1]`, and 0 here.
- `NumberCompose` takes only units that do not increase and are positive in Wolfram, and any list here.

## The native layer

`../NativeLayer.wls` proves the theorems of `Files.wl` once over a shared base of Lean declarations and saves them, so that
scripts about other functions, PureMath's, use them and prove none again. It has `RamanujanTau`'s too where its slice has the
facts of `Tau.lean`. Such a script takes `PATH-index.json` in place of a slice.

    BRIDGE_EXTRA=PATH-extra.wxf BRIDGE_SAVE=PATH wolframscript -f NativeLayer.wls BASE-index.json
    BRIDGE_SAVE=OTHER wolframscript -f PureMathBridge/CongruentQ.wls PATH-index.json
    BASE_SLICE=slice.wxf wolframscript -f RecheckStores.wls PATH-index.json OTHER-index.json

`PATH-index.json` says what it is over (`SharedBase`, `Extra` and `BaseHash`, the hash of all the records of TypeTheory's
`"NumberTheory"`), which file each name is from (`Sources`) and, in `Correspondences`, which theorem says what a function is
in Mathlib. A layer is named by the SHA-256 of `PATH-index.json`, since two layers over one base can have other parts. In it an
entry is found by `Head`, with its context, and `Domain`, the types of the arguments in order. `Type` and `Declaration`
are what TypeTheory gives for that head at these types. Each theorem has its `Limits`, empty where it holds for all arguments.
`Coverage` is `partial` where the row of `ledger.csv` has more theorems than the layer, which `NotHere` names, and `Missing`
has the rows that this layer has no theorem for.

- A script loads a file of theorems with `native[file]`, or some of them with `native[file, names]`. Over a layer this proves
  nothing. It stops if the layer was made from another version of the file or has only a part of what is asked for.
- A name the store has already is a problem, not a second declaration, whatever its statement is.
- Another base, extra slice, `NumberTheory`, TypeTheory or saved file is refused before anything is proved.
- Each store in the index of a script has `Correspondences` of its own, for the functions of `../PureMathBridge/targets.csv`.
  Their types are those of TypeTheory's reading, so a condition such as n > 0 is there as a `Subtype`.
- The index of a script has the names it adds (`Added`) and those of the layer its own terms mention (`Reused`).
  `RecheckStores.wls` finds both again from the terms, in a new kernel, with the signatures, statements and axioms.
