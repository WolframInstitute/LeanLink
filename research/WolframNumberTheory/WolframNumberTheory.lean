/- The Wolfram Language's number theory functions as thin definitions over Mathlib.

Each definition is the meaning of one overload of a Wolfram symbol. Where Mathlib's total function and Wolfram's
disagree at a point both define, the definition says so and takes Wolfram's value; where Wolfram has no value, the
definition keeps Mathlib's and Compare.wls counts the point as undefined. -/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Squarefree

namespace WolframLanguage

/-! Divisibility and primes -/
def Divisible (n m : ℕ) : Prop := m ∣ n
def Divisible.int (n m : ℤ) : Prop := m ∣ n
def PrimeQ (p : ℕ) : Prop := p.Prime
def PrimeQ.int (p : ℤ) : Prop := Prime p
def CompositeQ (n : ℕ) : Prop := 2 ≤ n ∧ ¬ n.Prime
def CoprimeQ (a b : ℕ) : Prop := a.Coprime b
def PrimePowerQ (n : ℕ) : Prop := IsPrimePow n
def SquareFreeQ (n : ℕ) : Prop := Squarefree n
def PerfectNumberQ (n : ℕ) : Prop := n.Perfect
def MersennePrimeExponentQ (p : ℕ) : Prop := (mersenne p).Prime
def GCD (a b : ℕ) : ℕ := a.gcd b
def GCD.int (a b : ℤ) : ℕ := Int.gcd a b
def LCM (a b : ℕ) : ℕ := a.lcm b
def PowerMod (a n m : ℕ) : ℕ := a ^ n % m

/-! Arithmetic functions -/
def EulerPhi (n : ℕ) : ℕ := n.totient
def DivisorSigma (k n : ℕ) : ℕ := ArithmeticFunction.sigma k n
def MoebiusMu (n : ℕ) : ℤ := ArithmeticFunction.moebius n
def LiouvilleLambda (n : ℕ) : ℤ := ArithmeticFunction.liouville n
def PrimeNu (n : ℕ) : ℕ := ArithmeticFunction.cardDistinctFactors n
def PrimeOmega (n : ℕ) : ℕ := ArithmeticFunction.cardFactors n
noncomputable def CarmichaelLambda (n : ℕ) : ℕ := ArithmeticFunction.carmichael n
def PrimePi (n : ℕ) : ℕ := n.primeCounting
/-- Wolfram counts the primes from 1, Mathlib's `Nat.nth` from 0. -/
noncomputable def Prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)
/-- Wolfram's `JacobiSymbol` is Kronecker's symbol: Mathlib's Jacobi symbol at the odd part of the modulus, the
character `χ₈` for each factor 2, the sign of `a` for a negative modulus, and at 0 whether `a` is a unit. -/
def JacobiSymbol (a n : ℤ) : ℤ :=
  if n = 0 then (if a.natAbs = 1 then 1 else 0)
  else (if n < 0 ∧ a < 0 then -1 else 1) * ZMod.χ₈ a ^ padicValNat 2 n.natAbs * jacobiSym a (n.natAbs / 2 ^ padicValNat 2 n.natAbs)
/-- At an odd natural modulus it is Mathlib's Jacobi symbol. -/
theorem JacobiSymbol_of_odd (a : ℤ) {n : ℕ} (h : Odd n) : JacobiSymbol a n = jacobiSym a n := by
  have h0 : n ≠ 0 := by rintro rfl; simp at h
  have h2 : padicValNat 2 n = 0 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd h.not_two_dvd_nat
  simp [JacobiSymbol, h0, h2]
def IntegerExponent (n b : ℕ) : ℕ := padicValNat b n

/-! Combinatorial sequences -/
def Factorial (n : ℕ) : ℕ := n.factorial
def Factorial2 (n : ℕ) : ℕ := n.doubleFactorial
def Binomial (n k : ℕ) : ℕ := n.choose k
def FactorialPower (n k : ℕ) : ℕ := n.descFactorial k
def Fibonacci (n : ℕ) : ℕ := Nat.fib n
def CatalanNumber (n : ℕ) : ℕ := catalan n
def Subfactorial (n : ℕ) : ℕ := numDerangements n
def StirlingS2 (n k : ℕ) : ℕ := Nat.stirlingSecond n k
/-- Wolfram's numbers of the first kind are signed, Mathlib's are not. -/
def StirlingS1 (n k : ℕ) : ℤ := (-1) ^ (n + k) * Nat.stirlingFirst n k
def BellB (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k
def PartitionsP (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)
def PartitionsQ (n : ℕ) : ℕ := (Nat.Partition.distincts n).card
def BernoulliB (n : ℕ) : ℚ := bernoulli n
def HarmonicNumber (n : ℕ) : ℚ := harmonic n

/-! Lists -/
def Divisors (n : ℕ) : List ℕ := n.divisors.sort (· ≤ ·)
/-- Wolfram's digits start at the most significant, and 0 has the one digit 0. -/
def IntegerDigits (n b : ℕ) : List ℕ := if n = 0 then [0] else (b.digits n).reverse
def IntegerLength (n b : ℕ) : ℕ := (b.digits n).length

instance (n m : ℕ) : Decidable (Divisible n m) := inferInstanceAs (Decidable (m ∣ n))
instance (n m : ℤ) : Decidable (Divisible.int n m) := inferInstanceAs (Decidable (m ∣ n))
instance (p : ℤ) : Decidable (PrimeQ.int p) := decidable_of_iff p.natAbs.Prime Int.prime_iff_natAbs_prime.symm
instance (p : ℕ) : Decidable (PrimeQ p) := inferInstanceAs (Decidable p.Prime)
instance (n : ℕ) : Decidable (CompositeQ n) := inferInstanceAs (Decidable (_ ∧ _))
instance (a b : ℕ) : Decidable (CoprimeQ a b) := inferInstanceAs (Decidable (a.Coprime b))
instance (n : ℕ) : Decidable (SquareFreeQ n) := inferInstanceAs (Decidable (Squarefree n))
instance (n : ℕ) : Decidable (PerfectNumberQ n) := inferInstanceAs (Decidable (_ ∧ _))
instance (p : ℕ) : Decidable (MersennePrimeExponentQ p) := inferInstanceAs (Decidable (mersenne p).Prime)

end WolframLanguage
