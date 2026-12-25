# Wolfram symbols as wrappers over Mathlib

A prototype of a Mathlib-backed number theory environment for TypeTheory: each Wolfram function is a one-line definition
over its Mathlib counterpart, so that Mathlib's theorems apply to it directly. The same method is meant to carry
PureMath's definitions. Nothing here is released.

| File | What it does |
| --- | --- |
| `WolframNumberTheory.lean` | 42 definitions for 39 Wolfram functions, over Mathlib v4.36.0 |
| `Values.lean`, `Compare.wls` | the wrappers' values on a grid, against the Wolfram kernel's |
| `Kernel.lean` | closed evaluations in Lean's kernel |
| `Cone.lean` | the Mathlib constants each wrapper needs |
| `OverNumberTheory.wls` | the slice checked over TypeTheory's `"NumberTheory"`, and library functions proved equal to Mathlib's |
| `Dictionary.wls` | the evidence for that renaming: every constant it skips has Lean's type, and every skipped definition is proved equal to Lean's |
| `Interface.wls` | equality, coercions and decisions in a store with Lean's constants only |

## Results (2026-12-22)

- **Values.** 36 of the 39 functions were compared at 7,034 points: 6,707 agree, 0 differ, and at 327 Wolfram has no
  value. `Prime`, `CarmichaelLambda` and `PrimePowerQ` do not run in Lean and were not compared. A grid is a test, not a
  proof of equivalence.
- **Size.** 2,343 constants with theorems as statements (634 of them axioms by that choice), 17,015 with every proof.
- **TypeTheory 0.99.0** accepts the statements-only slice in 13 s without its compiled kernel. The slice with proofs has
  not been checked.
- **Symbols.** Definitions such as `EulerPhi := "WolframLanguage.EulerPhi"` are accepted on top, and eight closed terms
  reduce to the right values.
- **Lean's kernel** computes 24 of 26 samples. `PartitionsP` and `Divisors` do not reduce.

- **One store.** The statements-only slice also checks over TypeTheory's `"NumberTheory"`, with Lean's core read as the
  Prelude's constants: `Nat` is `NonNegativeIntegers`, `Eq` is `Equal`, and so on for the logic, lists, pairs, subtypes
  and quotients. The kernel checks each new declaration after the renaming. The 59 constants the
  import skips are the Prelude's own: `Dictionary.wls` compares their types, constructors and recursors with Lean's, and
  proves the eleven definitions among them (`Nat.add`, `Nat.pow`, ...) equal to Lean's for all arguments, with no axioms. `"Decide"` and `==` then work on Mathlib's
  functions, and TypeTheory proves `Factorial[n] == Nat.factorial n` and `Binomial[n, k] == Nat.choose n k` for all
  arguments, with no axioms. This needs no conversion for the natural numbers.
- **Integers.** `../IntegerConversion` proves that `Integers` and Lean's `Int` are the same ordered ring: conversions
  inverse to each other that preserve the natural numbers, negation, `+`, `-`, `*` and `<=`, with every Lean proof under
  them checked.
- **Rationals.** The same folder proves that `Rationals` and Lean's `Rat` are the same ordered field, with the inverse of 0
  being 0 on both sides.

## What wrapping needs beyond a name

- `StirlingS1` is signed in Wolfram, `Prime` counts from 1, `IntegerDigits` starts at the most significant digit and
  gives `{0}` at 0, and `JacobiSymbol` is Kronecker's symbol, equal to Mathlib's `jacobiSym` at odd natural moduli
  (`JacobiSymbol_of_odd`).
- Mathlib has no Kronecker symbol, Lucas numbers, Farey sequence, Euler zigzag numbers, Ramanujan tau, Thue-Morse
  sequence or count of representations by squares under a name we found; these are defined from Mathlib's concepts.

## Open

- In a store without the Prelude, `==` needs a definition `Equal := Eq` and `"Decide"` does not work.
- A `Nat` to `Int` coercion lets `JacobiSymbol[2, 15]` elaborate and compute, in 5 s. Theorems that compute it take over
  15 s, so it needs a proved evaluator. Negative literals have no reading yet.
- A wrapper that does not compute needs an evaluator proved equal to it; today's NumberTheory definitions are candidates.

## Plan

1. Mathlib over the Prelude's own natural numbers and logic, as above, the conversion between `Integers` and `Int`, and the one between `Rationals` and `Rat`. Each library function is proved equal to its counterpart in that store.
2. A ledger with one row per overload: Wolfram symbol and type, Mathlib constant, where Wolfram has a value, whether it
   computes, and the evidence (same definition, proved equal, compared on a grid, no counterpart).
3. The remaining functions of the 98 in `"NumberTheory"`, and a checked proof-carrying slice.
4. PureMath, field by field: TypeTheoryFormalize reads the definition, and a theorem relates the reading to Mathlib's.
   PureMath documents about 4,200 symbols and Mathlib has about 37,500 user-facing definitions, so the ledger runs both
   ways, and lists the Mathlib definitions with no PureMath counterpart.
