/- TypeTheory's counts of primes and of prime factors. It decides primality and divisibility by procedures that give
Booleans, so the transcriptions take any two tests, with proofs that they are right. -/
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.Int.Basic
import IntegerFunctions

namespace TypeTheory
open ArithmeticFunction

theorem rec_bool {α : Type} (b : Bool) (f t : α) : Bool.rec (motive := fun _ => α) f t b = if b = true then t else f := by
  cases b <;> rfl

noncomputable def primePi (p : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun d s => Bool.rec (motive := fun _ => ℕ) s (s + 1) (p (d + 1))) n
noncomputable def primeNu (p : ℕ → Bool) (v : ℕ → ℕ → Bool) (n m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun d s => Bool.rec (motive := fun _ => ℕ) s (Bool.rec (motive := fun _ => ℕ) s (s + 1) (p (d + 1))) (v n (d + 1))) m
noncomputable def exponentOf (v : ℕ → ℕ → Bool) (n b m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k s => Bool.rec (motive := fun _ => ℕ) s (s + 1) (v n (b ^ (k + 1)))) m
noncomputable def primeOmega (p : ℕ → Bool) (v : ℕ → ℕ → Bool) (n m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun d s => Bool.rec (motive := fun _ => ℕ) s
      (Bool.rec (motive := fun _ => ℕ) s (s + exponentOf v n (d + 1) n) (p (d + 1))) (v n (d + 1))) m

section
variable (p : ℕ → Bool) (hp : ∀ d, p d = true ↔ Nat.Prime d) (v : ℕ → ℕ → Bool) (hv : ∀ n d, v n d = true ↔ d ∣ n)
include hp

theorem primePi_eq (n : ℕ) : primePi p n = Nat.primeCounting n := by
  induction n with
  | zero => simp [primePi, Nat.primeCounting, Nat.primeCounting', Nat.count_succ, Nat.not_prime_zero]
  | succ n ih =>
    have h : primePi p (n + 1) = if p (n + 1) = true then primePi p n + 1 else primePi p n := rec_bool ..
    rw [h, ih, Nat.primeCounting, Nat.primeCounting, Nat.primeCounting', Nat.count_succ _ (n + 1)]
    simp only [hp]; split_ifs <;> rfl

include hv
theorem primeNu_sum (n m : ℕ) : primeNu p v n m = ∑ d ∈ Finset.Icc 1 m, if d.Prime ∧ d ∣ n then 1 else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : primeNu p v n (m + 1) =
        if v n (m + 1) = true then (if p (m + 1) = true then primeNu p v n m + 1 else primeNu p v n m) else primeNu p v n m :=
      (rec_bool ..).trans (by rw [rec_bool]; rfl)
    rw [h, Finset.sum_Icc_succ_top (by omega), ih]
    simp only [hp, hv]; split_ifs <;> simp_all

omit hp in
theorem exponentOf_eq (n q : ℕ) (hn : n ≠ 0) (hq : q.Prime) (m : ℕ) : exponentOf v n q m = min m (n.factorization q) := by
  induction m with
  | zero => simp [exponentOf]
  | succ m ih =>
    have h : exponentOf v n q (m + 1) = if v n (q ^ (m + 1)) = true then exponentOf v n q m + 1 else exponentOf v n q m := rec_bool ..
    rw [h, ih]
    simp only [hv, hq.pow_dvd_iff_le_factorization hn]; split_ifs <;> omega

theorem primeOmega_sum (n m : ℕ) (hn : n ≠ 0) :
    primeOmega p v n m = ∑ d ∈ Finset.Icc 1 m, if d.Prime ∧ d ∣ n then n.factorization d else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : primeOmega p v n (m + 1) = if v n (m + 1) = true then
        (if p (m + 1) = true then primeOmega p v n m + exponentOf v n (m + 1) n else primeOmega p v n m) else primeOmega p v n m :=
      (rec_bool ..).trans (by rw [rec_bool]; rfl)
    rw [h, Finset.sum_Icc_succ_top (by omega), ih]
    simp only [hp, hv]
    split_ifs with h1 h2 h3 h4
    · rw [exponentOf_eq v hv n (m + 1) hn h2, min_eq_right (Nat.factorization_lt _ hn).le]
    all_goals simp_all

omit hp hv in
theorem filter_eq (n : ℕ) (hn : n ≠ 0) : (Finset.Icc 1 n).filter (fun d => d.Prime ∧ d ∣ n) = n.primeFactors := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
  exact ⟨fun h => ⟨h.2.1, h.2.2, hn⟩, fun h => ⟨⟨h.1.pos, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h.2.1⟩, h.1, h.2.1⟩⟩

/-- Mathlib's arithmetic functions as functions of a natural number. -/
def omega (n : ℕ) : ℕ := cardDistinctFactors n
def bigOmega (n : ℕ) : ℕ := cardFactors n
theorem primeNu_eq (n : ℕ) : primeNu p v n n = omega n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [primeNu, omega]
  · rw [primeNu_sum p hp v hv, ← Finset.sum_filter, filter_eq n hn, Finset.sum_const, smul_eq_mul, mul_one]; rfl
theorem primeOmega_eq (n : ℕ) : primeOmega p v n n = bigOmega n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [primeOmega, bigOmega]
  · rw [primeOmega_sum p hp v hv n n hn, ← Finset.sum_filter, filter_eq n hn, bigOmega, cardFactors_eq_sum_factorization]; rfl
end

def mu (n : ℕ) : ℤ := moebius n
def lambda (n : ℕ) : ℤ := liouville n
def squarefree (n : ℕ) : Prop := Squarefree n
def primePower (n : ℕ) : Prop := IsPrimePow n
theorem squarefree_iff (n : ℕ) : Nat.le 1 n ∧ bigOmega n = omega n ↔ squarefree n := by
  constructor
  · rintro ⟨h, he⟩; exact (cardDistinctFactors_eq_cardFactors_iff_squarefree (Nat.ne_of_gt h)).mp he.symm
  · intro h
    have h0 : n ≠ 0 := h.ne_zero
    exact ⟨Nat.pos_of_ne_zero h0, ((cardDistinctFactors_eq_cardFactors_iff_squarefree h0).mpr h).symm⟩
theorem primePower_iff (n : ℕ) : omega n = 1 ↔ primePower n := cardDistinctFactors_eq_one_iff
theorem mu_squarefree (n : ℕ) (h : squarefree n) : Int.pow (Int.neg (Int.ofNat 1)) (omega n) = mu n := by
  rw [((squarefree_iff n).mpr h).2.symm, mu, moebius_apply_of_squarefree h]; rfl
theorem mu_zero (n : ℕ) (h : ¬ squarefree n) : Int.ofNat 0 = mu n := (moebius_eq_zero_of_not_squarefree h).symm
theorem lambda_eq (n : ℕ) (h : Nat.le 1 n) : Int.pow (Int.neg (Int.ofNat 1)) (bigOmega n) = lambda n := by
  rw [lambda, liouville_apply (Nat.ne_of_gt h)]; rfl

def integerSquarefree (x : ℤ) : Prop := Squarefree x
theorem integerSquarefree_iff (x : ℤ) : squarefree (Int.natAbs x) ↔ integerSquarefree x := Int.squarefree_natAbs

end TypeTheory
