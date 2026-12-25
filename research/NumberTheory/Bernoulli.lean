/- TypeTheory's BernoulliB, transcribed: the double sum of (-1)^j C(k, j) j^n / (k + 1), and Mathlib's Bernoulli numbers
and polynomials. Both are the coefficient of N in the polynomial that sums x^n for x < N. -/
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Sum
import ListProducts

namespace TypeTheory
open Polynomial

/-- The sum of (-1)^j C(k, j) j^n for j ≤ i. -/
def alternatingTo (n k i : ℕ) : ℤ := ∑ j ∈ Finset.range (i + 1), (-1) ^ j * (Nat.choose k j : ℤ) * (j : ℤ) ^ n
def alternating (n k : ℕ) : ℤ := alternatingTo n k k
theorem alternatingTo_zero (n k : ℕ) : Int.ofNat (0 ^ n) = alternatingTo n k 0 := by
  simp [alternatingTo]
theorem alternatingTo_even (n k i : ℕ) (h : mod i 2 = 0) :
    Int.sub (alternatingTo n k i) (Int.ofNat (Nat.choose k (i + 1) * (i + 1) ^ n)) = alternatingTo n k (i + 1) := by
  rw [mod_eq] at h
  rw [alternatingTo, alternatingTo, Finset.sum_range_succ (n := i + 1), (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr (Nat.even_iff.mpr h))).neg_one_pow]
  show _ - ((Nat.choose k (i + 1) * (i + 1) ^ n : ℕ) : ℤ) = _
  push_cast; ring
theorem alternatingTo_odd (n k i : ℕ) (h : ¬ mod i 2 = 0) :
    Int.add (alternatingTo n k i) (Int.ofNat (Nat.choose k (i + 1) * (i + 1) ^ n)) = alternatingTo n k (i + 1) := by
  rw [mod_eq] at h
  have h' : i % 2 ≠ 0 := h
  rw [alternatingTo, alternatingTo, Finset.sum_range_succ (n := i + 1), (Nat.even_add_one.mpr (fun e => h' (Nat.even_iff.mp e))).neg_one_pow]
  show _ + ((Nat.choose k (i + 1) * (i + 1) ^ n : ℕ) : ℤ) = _
  push_cast; ring
theorem alternating_eq (n : ℕ) : ∀ k, alternating n k = (-1) ^ k * (Nat.factorial k * Nat.stirlingSecond n k : ℕ) := by
  induction n with
  | zero =>
    intro k
    have h := Int.alternating_sum_range_choose (n := k)
    rw [alternating, alternatingTo]
    simp only [_root_.pow_zero, mul_one]
    rw [h]
    cases k with
    | zero => simp
    | succ k => simp [Nat.stirlingSecond_zero_succ]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [alternating, alternatingTo, Nat.stirlingSecond_succ_zero]
    | succ k =>
      have e : alternating (n + 1) (k + 1) = (k + 1) * (alternating n (k + 1) - alternating n k) := by
        have last : alternating n k = ∑ j ∈ Finset.range (k + 1 + 1), (-1) ^ j * (Nat.choose k j : ℤ) * (j : ℤ) ^ n := by
          rw [Finset.sum_range_succ, Nat.choose_succ_self]; simp [alternating, alternatingTo]
        rw [last, alternating, alternating, alternatingTo, alternatingTo, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj : j ≤ k + 1 := by rw [Finset.mem_range] at hj; omega
        have c : ((k + 1 : ℕ) : ℤ) * (Nat.choose k j : ℤ) = (Nat.choose (k + 1) j : ℤ) * (((k + 1 : ℕ) : ℤ) - (j : ℤ)) := by
          rw [← Nat.cast_sub hj]
          have := Nat.choose_mul_succ_eq k j
          push_cast [← this]
          have := congrArg (Nat.cast (R := ℤ)) this
          push_cast at this ⊢
          linarith
        push_cast at c
        rw [_root_.pow_succ]
        linear_combination (-1) ^ j * (j : ℤ) ^ n * c
      rw [e, ih, ih, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      push_cast; ring
theorem sum_desc (k N : ℕ) : (∑ x ∈ Finset.range N, Nat.descFactorial x k) * (k + 1) = Nat.descFactorial N (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, ih, Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    rcases Nat.lt_or_ge N k with h | h
    · rw [Nat.descFactorial_of_lt h]; simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]; ring
theorem coeff_desc (k : ℕ) : (descPochhammer ℚ (k + 1)).coeff 1 = (-1) ^ k * (Nat.factorial k : ℚ) := by
  rw [descPochhammer_succ_left, coeff_X_mul, coeff_zero_eq_eval_zero, eval_comp, descPochhammer_eval_eq_prod_range]
  simp only [eval_sub, eval_X, eval_one]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, _root_.pow_succ]; push_cast; ring

/-- The sum over k ≤ m of the alternating sums over k + 1. -/
def bernoulliTo (n m : ℕ) : ℚ := ∑ k ∈ Finset.range (m + 1), (alternating n k : ℚ) * ((k : ℚ) + 1)⁻¹
theorem bernoulliTo_eq (n : ℕ) : bernoulliTo n n = _root_.bernoulli n := by
  let P : ℚ[X] := ∑ k ∈ Finset.range (n + 1), C ((Nat.stirlingSecond n k : ℚ) * ((k : ℚ) + 1)⁻¹) * descPochhammer ℚ (k + 1)
  let Q : ℚ[X] := ∑ i ∈ Finset.range (n + 1), C (_root_.bernoulli i * (Nat.choose (n + 1) i : ℚ) / ((n : ℚ) + 1)) * X ^ (n + 1 - i)
  have h : P = Q := by
    refine eq_of_infinite_eval_eq P Q (Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))))
    rintro _ ⟨N, rfl⟩
    show eval (N : ℚ) P = eval (N : ℚ) Q
    have h1 : eval (N : ℚ) Q = ∑ x ∈ Finset.range N, (x : ℚ) ^ n := by
      rw [sum_range_pow, eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_mul, eval_C, eval_pow, eval_X]; ring
    have h2 : eval (N : ℚ) P = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℚ) * ∑ x ∈ Finset.range N, (Nat.descFactorial x k : ℚ) := by
      rw [eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, ← sum_desc]
      have : (k : ℚ) + 1 ≠ 0 := by positivity
      push_cast; field_simp
    rw [h1, h2]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := congrArg (Nat.cast (R := ℚ)) (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial x n)
    push_cast at this; rw [this]
  have hc := congrArg (fun p : ℚ[X] => p.coeff 1) h
  simp only [P, Q, finsetSum_coeff, coeff_C_mul, coeff_desc, coeff_X_pow] at hc
  have hq : ∑ i ∈ Finset.range (n + 1), _root_.bernoulli i * (Nat.choose (n + 1) i : ℚ) / ((n : ℚ) + 1) * (if 1 = n + 1 - i then 1 else 0) = _root_.bernoulli n := by
    rw [Finset.sum_eq_single n]
    · have : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [ite_eq_left (by omega), Nat.choose_succ_self_right]; push_cast; field_simp
    · intro i hi hne; rw [Finset.mem_range] at hi; rw [ite_eq_right (by omega), mul_zero]
    · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
  rw [hq] at hc
  rw [← hc, bernoulliTo]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [alternating_eq]; push_cast; ring

/- === the steps of the sums === -/
theorem bernoulliTo_zero (n : ℕ) : Rat.ofInt (alternating n 0) = bernoulliTo n 0 := by
  rw [bernoulliTo, Finset.sum_range_one]; show ((alternating n 0 : ℤ) : ℚ) = _; simp
theorem bernoulliTo_succ (n m : ℕ) : Rat.add (bernoulliTo n m) (Rat.mul (Rat.ofInt (alternating n (m + 1))) (Rat.inv (Rat.add (Rat.ofInt (Int.ofNat m)) (Rat.ofInt (Int.ofNat 2))))) = bernoulliTo n (m + 1) := by
  rw [bernoulliTo, bernoulliTo, Finset.sum_range_succ (n := m + 1)]
  show _ + ((alternating n (m + 1) : ℤ) : ℚ) * (((m : ℤ) : ℚ) + ((2 : ℤ) : ℚ))⁻¹ = _
  congr 3; push_cast; ring
def ratPower (x : ℚ) (n : ℕ) : ℚ := x ^ n
theorem ratPower_zero (x : ℚ) : Rat.ofInt (Int.ofNat 1) = ratPower x 0 := by rw [ratPower, _root_.pow_zero]; rfl
theorem ratPower_succ (x : ℚ) (n : ℕ) : Rat.mul (ratPower x n) x = ratPower x (n + 1) := by rw [ratPower, ratPower, _root_.pow_succ]; rfl
noncomputable def bernoulliAt (n : ℕ) (x : ℚ) : ℚ := (Polynomial.bernoulli n).eval x
def bernoulliNumber (n : ℕ) : ℚ := _root_.bernoulli n
theorem bernoulliNumber_eq (n : ℕ) : bernoulliTo n n = bernoulliNumber n := bernoulliTo_eq n
def bernoulliAtTo (n : ℕ) (x : ℚ) (m : ℕ) : ℚ := ∑ i ∈ Finset.range (m + 1), (Nat.choose n i : ℚ) * _root_.bernoulli i * x ^ (n - i)
theorem bernoulliAtTo_zero (n : ℕ) (x : ℚ) : ratPower x n = bernoulliAtTo n x 0 := by simp [ratPower, bernoulliAtTo]
theorem bernoulliAtTo_succ (n : ℕ) (x : ℚ) (m : ℕ) :
    Rat.add (bernoulliAtTo n x m) (Rat.mul (Rat.mul (Rat.ofInt (Int.ofNat (Nat.choose n (m + 1)))) (bernoulliNumber (m + 1))) (ratPower x (Nat.sub n (m + 1)))) = bernoulliAtTo n x (m + 1) := by
  rw [bernoulliAtTo, bernoulliAtTo, Finset.sum_range_succ (n := m + 1)]; rfl
theorem bernoulliAtTo_eq (n : ℕ) (x : ℚ) : bernoulliAtTo n x n = bernoulliAt n x := by
  rw [bernoulliAt, Polynomial.bernoulli, eval_finsetSum, bernoulliAtTo]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial]; ring

end TypeTheory
