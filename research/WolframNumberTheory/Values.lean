/- The wrappers' values on a grid, as Wolfram Language input, for Compare.wls. -/
import WolframNumberTheory
open WolframLanguage

class WL (α : Type) where show' : α → String
instance : WL ℕ := ⟨toString⟩
instance : WL ℤ := ⟨toString⟩
instance : WL ℚ := ⟨fun q => s!"({q.num})/{q.den}"⟩
instance : WL Bool := ⟨fun b => if b then "True" else "False"⟩
instance [WL α] : WL (List α) := ⟨fun l => "{" ++ ", ".intercalate (l.map WL.show') ++ "}"⟩

def one [WL α] (name : String) (hi : ℕ) (f : ℕ → α) : IO Unit :=
  for n in List.range (hi + 1) do IO.println s!"{name}[{n}] -> {WL.show' (f n)}"
def two [WL α] (name : String) (hi hj : ℕ) (f : ℕ → ℕ → α) : IO Unit :=
  for n in List.range (hi + 1) do for m in List.range (hj + 1) do IO.println s!"{name}[{n}, {m}] -> {WL.show' (f n m)}"
def ints [WL α] (name : String) (h : ℕ) (f : ℤ → ℤ → α) : IO Unit :=
  for i in List.range (2 * h + 1) do for j in List.range (2 * h + 1) do
    let a : ℤ := i - h; let b : ℤ := j - h
    IO.println s!"{name}[{a}, {b}] -> {WL.show' (f a b)}"

#eval do
  two "Divisible" 12 12 fun n m => decide (Divisible n m)
  ints "Divisible" 6 fun n m => decide (Divisible.int n m)
  one "PrimeQ" 120 fun n => decide (PrimeQ n)
  for i in List.range 81 do
    let p : ℤ := i - 40
    IO.println s!"PrimeQ[{p}] -> {WL.show' (decide (PrimeQ.int p))}"
  one "CompositeQ" 60 fun n => decide (CompositeQ n)
  two "CoprimeQ" 12 12 fun n m => decide (CoprimeQ n m)
  one "SquareFreeQ" 80 fun n => decide (SquareFreeQ n)
  one "PerfectNumberQ" 40 fun n => decide (PerfectNumberQ n)
  one "MersennePrimeExponentQ" 14 fun n => decide (MersennePrimeExponentQ n)
  two "GCD" 15 15 GCD
  ints "GCD" 8 GCD.int
  two "LCM" 15 15 LCM
  for a in List.range 7 do for n in List.range 6 do for m in List.range 7 do
    IO.println s!"PowerMod[{a}, {n}, {m}] -> {PowerMod a n m}"
#eval do
  one "EulerPhi" 60 EulerPhi
  two "DivisorSigma" 3 30 DivisorSigma
  one "MoebiusMu" 60 MoebiusMu
  one "LiouvilleLambda" 60 LiouvilleLambda
  one "PrimeNu" 60 PrimeNu
  one "PrimeOmega" 60 PrimeOmega
  one "PrimePi" 60 PrimePi
  ints "JacobiSymbol" 24 JacobiSymbol
  two "IntegerExponent" 40 6 IntegerExponent
#eval do
  one "Factorial" 20 Factorial
  one "Factorial2" 20 Factorial2
  two "Binomial" 12 14 Binomial
  two "FactorialPower" 10 12 FactorialPower
  one "Fibonacci" 60 Fibonacci
  one "CatalanNumber" 11 CatalanNumber
  one "Subfactorial" 15 Subfactorial
  two "StirlingS2" 9 10 StirlingS2
  two "StirlingS1" 9 10 StirlingS1
  one "BellB" 10 BellB
  one "PartitionsP" 7 PartitionsP
  one "PartitionsQ" 7 PartitionsQ
  one "BernoulliB" 14 BernoulliB
  one "HarmonicNumber" 15 HarmonicNumber
  one "Divisors" 40 Divisors
  two "IntegerDigits" 40 12 IntegerDigits
  two "IntegerLength" 40 12 IntegerLength
