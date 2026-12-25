/- Binomial coefficients and their relatives at the integers, the Bell numbers and Carmichael's function. -/
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import BitFunctions

namespace TypeTheory

/- === binomial coefficients === -/
/-- Mathlib's binomial coefficient of an integer n for k ≥ 0. Below 0 it is that of n and n - k where k ≤ n < 0, and 0
elsewhere. -/
noncomputable def integerBinomial (n k : ℤ) : ℤ :=
  if 0 ≤ k then Ring.choose n k.toNat else if n < 0 ∧ k ≤ n then Ring.choose n (n - k).toNat else 0
theorem choose_below (a j : ℕ) (ha : 1 ≤ a) : Ring.choose (-(a : ℤ)) j = (-1) ^ j * (Nat.choose (j + a - 1) j : ℤ) := by
  have h : (a : ℤ) + j - 1 = ((j + a - 1 : ℕ) : ℤ) := by omega
  rw [Ring.choose_neg, h, Ring.choose_natCast, Units.smul_def, smul_eq_mul, Int.coe_negOnePow_natCast]
section
variable (x y : ℤ) (n k : ℕ) (hn : n = Int.natAbs x) (hk : k = Int.natAbs y)
include hn hk
theorem binomial_nonnegative (h : Int.le (Int.ofNat 0) x) (g : ¬ less y (Int.ofNat 0)) : Int.ofNat (Nat.choose n k) = integerBinomial x y := by
  have hy := nonnegative_eq y k hk g
  rw [natural_of x n hn h, hy, integerBinomial, ite_eq_left (Int.natCast_nonneg k), Int.toNat_natCast]
  exact (Ring.choose_natCast n k).symm
omit hn hk in
theorem binomial_zero (h : Int.le (Int.ofNat 0) x) (g : less y (Int.ofNat 0)) : Int.ofNat 0 = integerBinomial x y := by
  have h : 0 ≤ x := h
  have g : y < 0 := g
  rw [integerBinomial, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
theorem binomial_even (h : ¬ Int.le (Int.ofNat 0) x) (g : Int.le (Int.ofNat 0) y) (e : mod k 2 = 0) :
    Int.ofNat (Nat.choose (Nat.sub (k + n) 1) k) = integerBinomial x y := by
  obtain ⟨hx, h1⟩ := negative_eq x n hn (less_of_not x h)
  rw [hx, natural_of y k hk g, integerBinomial, ite_eq_left (show (0 : ℤ) ≤ Int.ofNat k from Int.natCast_nonneg k)]
  show _ = Ring.choose (-(n : ℤ)) k
  rw [choose_below n k h1, sign_even k e, one_mul]; rfl
theorem binomial_odd (h : ¬ Int.le (Int.ofNat 0) x) (g : Int.le (Int.ofNat 0) y) (e : ¬ mod k 2 = 0) :
    Int.neg (Int.ofNat (Nat.choose (Nat.sub (k + n) 1) k)) = integerBinomial x y := by
  obtain ⟨hx, h1⟩ := negative_eq x n hn (less_of_not x h)
  rw [hx, natural_of y k hk g, integerBinomial, ite_eq_left (show (0 : ℤ) ≤ Int.ofNat k from Int.natCast_nonneg k)]
  show _ = Ring.choose (-(n : ℤ)) k
  rw [choose_below n k h1, sign_odd k ((mod_two k).resolve_left e), neg_one_mul]; rfl
theorem binomial_below (h : ¬ Int.le (Int.ofNat 0) x) (g : ¬ Int.le (Int.ofNat 0) y) (l : Int.le y x) :
    integerBinomial x y = (-1) ^ (k - n) * (Nat.choose (k - 1) (k - n) : ℤ) := by
  obtain ⟨hx, h1⟩ := negative_eq x n hn (less_of_not x h)
  obtain ⟨hy, h2⟩ := negative_eq y k hk (less_of_not y g)
  have l : y ≤ x := l
  have e : (x - y).toNat = k - n := by omega
  rw [integerBinomial, ite_eq_right (by omega), ite_eq_left (by omega), e, hx, choose_below n (k - n) h1, show k - n + n - 1 = k - 1 by omega]
theorem binomial_below_even (h : ¬ Int.le (Int.ofNat 0) x) (g : ¬ Int.le (Int.ofNat 0) y) (l : Int.le y x) (e : mod (Nat.sub k n) 2 = 0) :
    Int.ofNat (Nat.choose (Nat.sub k 1) (Nat.sub k n)) = integerBinomial x y := by
  rw [binomial_below x y n k hn hk h g l]
  show _ = (-1) ^ (Nat.sub k n) * _
  rw [sign_even _ e, one_mul]; rfl
theorem binomial_below_odd (h : ¬ Int.le (Int.ofNat 0) x) (g : ¬ Int.le (Int.ofNat 0) y) (l : Int.le y x) (e : ¬ mod (Nat.sub k n) 2 = 0) :
    Int.neg (Int.ofNat (Nat.choose (Nat.sub k 1) (Nat.sub k n))) = integerBinomial x y := by
  rw [binomial_below x y n k hn hk h g l]
  show _ = (-1) ^ (Nat.sub k n) * _
  rw [sign_odd _ ((mod_two _).resolve_left e), neg_one_mul]; rfl
omit hn hk in
theorem binomial_between (_ : ¬ Int.le (Int.ofNat 0) x) (g : ¬ Int.le (Int.ofNat 0) y) (l : ¬ Int.le y x) : Int.ofNat 0 = integerBinomial x y := by
  have l : ¬ y ≤ x := l
  have g : ¬ 0 ≤ y := g
  rw [integerBinomial, ite_eq_right g, ite_eq_right (by omega)]; rfl
end

/-- The Catalan numbers at the integers, by the formula with two binomial coefficients. -/
noncomputable def integerCatalan (x : ℤ) : ℤ := integerBinomial (2 * x) x - integerBinomial (2 * x) (x + 1)
theorem catalan_nonnegative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : ¬ less x (Int.ofNat 0)) : Int.ofNat (catalan n) = integerCatalan x := by
  rw [nonnegative_eq x n hn h, integerCatalan, integerBinomial, integerBinomial, ite_eq_left (Int.natCast_nonneg n), ite_eq_left (by omega)]
  have e1 : (2 : ℤ) * n = ((2 * n : ℕ) : ℤ) := by push_cast; rfl
  have e2 : ((n : ℤ) + 1).toNat = n + 1 := by omega
  rw [e1, e2, Int.toNat_natCast, Ring.choose_natCast, Ring.choose_natCast]
  show (catalan n : ℤ) = _
  have h1 : (n + 1) * catalan n = Nat.choose (2 * n) n := succ_mul_catalan_eq_centralBinom n
  have h2 := Nat.choose_succ_right_eq (2 * n) n
  rw [show 2 * n - n = n by omega] at h2
  have h1' : ((n : ℤ) + 1) * catalan n = Nat.choose (2 * n) n := by exact_mod_cast h1
  have h2' : (Nat.choose (2 * n) (n + 1) : ℤ) * (n + 1) = Nat.choose (2 * n) n * n := by exact_mod_cast h2
  have h3 : ((n : ℤ) + 1) ≠ 0 := by omega
  refine mul_left_cancel₀ h3 ?_
  linear_combination h1' + h2'
theorem catalan_minus_one (x : ℤ) (h : x = Int.neg (Int.ofNat 1)) : Int.neg (Int.ofNat 1) = integerCatalan x := by
  subst h
  show (-1 : ℤ) = integerBinomial (-2) (-1) - integerBinomial (-2) 0
  rw [integerBinomial, integerBinomial, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (le_refl _)]
  show (-1 : ℤ) = 0 - Ring.choose (-2) 0
  rw [Ring.choose_zero_right]; rfl
theorem catalan_below (x : ℤ) (h : less x (Int.ofNat 0)) (g : ¬ x = Int.neg (Int.ofNat 1)) : Int.ofNat 0 = integerCatalan x := by
  have h : x < 0 := h
  have g : ¬ x = -1 := g
  rw [integerCatalan, integerBinomial, integerBinomial, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/- === products === -/
/-- 1 ^ 1 2 ^ 2 ... n ^ n, and below 0 its continuation by H (x - 1) = H x / x ^ x. -/
def integerHyperfactorial : ℤ → ℤ
  | Int.ofNat n => (powerProduct n : ℤ)
  | Int.negSucc m => ∏ k ∈ Finset.Icc 1 m, (-(k : ℤ)) ^ k
theorem hyperfactorial_sign (m : ℕ) : integerHyperfactorial (Int.negSucc m) = (-1) ^ ((m + 1) / 2) * (powerProduct m : ℤ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : integerHyperfactorial (Int.negSucc (m + 1)) = integerHyperfactorial (Int.negSucc m) * (-((m + 1 : ℕ) : ℤ)) ^ (m + 1) := Finset.prod_Icc_succ_top (by omega) _
    have h2 : powerProduct (m + 1) = powerProduct m * (m + 1) ^ (m + 1) := Finset.prod_Icc_succ_top (by omega) _
    have h3 : (-1 : ℤ) ^ ((m + 1 + 1) / 2) = (-1) ^ ((m + 1) / 2) * (-1) ^ (m + 1) := by
      rw [← _root_.pow_add]
      obtain ⟨q, hq⟩ := Nat.even_or_odd' m
      rcases hq with rfl | rfl
      · rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega, show (2 * q + 1) / 2 + (2 * q + 1) = q + 1 + 2 * q by omega, _root_.pow_add _ (q + 1), pow_mul]; simp
      · rw [show (2 * q + 1 + 1 + 1) / 2 = q + 1 by omega, show (2 * q + 1 + 1) / 2 + (2 * q + 1 + 1) = q + 1 + 2 * (q + 1) by omega, _root_.pow_add _ (q + 1), pow_mul]; simp
    rw [h1, ih, h2, h3, neg_pow ((m + 1 : ℕ) : ℤ)]; push_cast; ring
theorem hyperfactorial_even (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : less x (Int.ofNat 0)) (e : mod (quotient n 2) 2 = 0) :
    Int.ofNat (powerProduct (Nat.sub n 1)) = integerHyperfactorial x := by
  obtain ⟨m, rfl, rfl⟩ := below x n hn h
  rw [quotient_eq] at e
  rw [hyperfactorial_sign, sign_even _ e, one_mul]; rfl
theorem hyperfactorial_odd (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : less x (Int.ofNat 0)) (e : ¬ mod (quotient n 2) 2 = 0) :
    Int.neg (Int.ofNat (powerProduct (Nat.sub n 1))) = integerHyperfactorial x := by
  obtain ⟨m, rfl, rfl⟩ := below x n hn h
  rw [quotient_eq] at e
  rw [hyperfactorial_sign, sign_odd _ ((mod_two _).resolve_left e), neg_one_mul]; rfl
theorem hyperfactorial_nonnegative (x : ℤ) (n : ℕ) (hn : n = Int.natAbs x) (h : ¬ less x (Int.ofNat 0)) : Int.ofNat (powerProduct n) = integerHyperfactorial x := by
  rw [nonnegative_eq x n hn h]; rfl

/-- x (x - h) ... (x - (k - 1) h) -/
def stepPower (x : ℤ) (h : ℤ) (k : ℕ) : ℤ := ∏ j ∈ Finset.range k, (x - j * h)
theorem stepPower_zero (x h : ℤ) : Int.ofNat 1 = stepPower x h 0 := rfl
theorem stepPower_succ (x h : ℤ) (j : ℕ) : Int.mul (stepPower x h j) (Int.add x (Int.mul (Int.neg (Int.ofNat j)) h)) = stepPower x h (j + 1) := by
  rw [stepPower, stepPower, Finset.prod_range_succ]
  show _ * (x + -(j : ℤ) * h) = _
  ring
noncomputable def fallingPower (x : ℤ) (k : ℕ) : ℤ := (descPochhammer ℤ k).eval x
theorem fallingPower_eq (x : ℤ) (k : ℕ) : stepPower x (Int.ofNat 1) k = fallingPower x k := by
  rw [fallingPower, descPochhammer_eval_eq_prod_range, stepPower]
  exact Finset.prod_congr rfl fun j _ => by show x - (j : ℤ) * 1 = _; ring

/- === Bell numbers === -/
noncomputable def bell (n m : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) (stirlingS2 n 0) (fun k s => s + stirlingS2 n (k + 1)) m
noncomputable def bellPolynomial (n x m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (stirlingS2 n 0) (fun k s => s + stirlingS2 n (k + 1) * x ^ (k + 1)) m
/-- The Bell (or Touchard) polynomial: Mathlib has none under a name we found. -/
def touchard (n x : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k * x ^ k
theorem bellPolynomial_eq (n x : ℕ) : bellPolynomial n x n = touchard n x := by
  have h : ∀ m, bellPolynomial n x m = ∑ k ∈ Finset.range (m + 1), Nat.stirlingSecond n k * x ^ k := by
    intro m
    induction m with
    | zero => show stirlingS2 n 0 = _; rw [stirlingS2_eq]; simp
    | succ m ih => rw [Finset.sum_range_succ, ← ih, ← stirlingS2_eq]; rfl
  exact h n
theorem stirling_sum (n : ℕ) : ∀ k, Nat.stirlingSecond (n + 1) (k + 1) = ∑ i ∈ Finset.range (n + 1), Nat.choose n i * Nat.stirlingSecond i k := by
  induction n with
  | zero => intro k; cases k <;> simp [Nat.stirlingSecond]
  | succ n ih =>
    intro k
    have h : ∑ i ∈ Finset.range (n + 1 + 1), Nat.choose (n + 1) i * Nat.stirlingSecond i k =
        (∑ i ∈ Finset.range (n + 1), Nat.choose n i * Nat.stirlingSecond i k) + ∑ i ∈ Finset.range (n + 1), Nat.choose n i * Nat.stirlingSecond (i + 1) k := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_succ_succ, Nat.add_mul, Finset.sum_add_distrib]
      have e : ∑ i ∈ Finset.range (n + 1), Nat.choose n (i + 1) * Nat.stirlingSecond (i + 1) k + Nat.choose n 0 * Nat.stirlingSecond 0 k =
          ∑ i ∈ Finset.range (n + 1), Nat.choose n i * Nat.stirlingSecond i k := by
        rw [← Finset.sum_range_succ' (fun i => Nat.choose n i * Nat.stirlingSecond i k), Finset.sum_range_succ]; simp
      rw [← e]; simp; ring
    rw [h, ← ih k]
    cases k with
    | zero => simp [Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_one_right]
    | succ k =>
      have e : ∑ i ∈ Finset.range (n + 1), Nat.choose n i * Nat.stirlingSecond (i + 1) (k + 1) =
          (k + 1) * Nat.stirlingSecond (n + 1) (k + 1 + 1) + Nat.stirlingSecond (n + 1) (k + 1) := by
        rw [ih (k + 1), ih k, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [Nat.stirlingSecond_succ_succ]; ring
      rw [e, Nat.stirlingSecond_succ_succ (n + 1)]; ring
theorem touchard_one (n : ℕ) : touchard n 1 = Nat.bell n := by
  have hs : ∀ n, touchard n 1 = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k := fun n => by simp [touchard]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [hs, Nat.bell_zero]; simp
    | succ n =>
      rw [hs, Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, Nat.add_zero]
      simp only [stirling_sum]
      rw [Finset.sum_comm, Nat.bell_succ, show Finset.Iic n = Finset.range (n + 1) by ext i; simp,
        ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi : i < n + 1 := Finset.mem_range.mp hi
      rw [← Finset.mul_sum, show n + 1 - 1 - i = n - i by omega, Nat.choose_symm (by omega), ← ih (n - i) (by omega), hs]
      congr 1
      rw [← Finset.sum_range_add_sum_Ico _ (show n - i + 1 ≤ n + 1 by omega)]
      refine Nat.add_eq_left.mpr (Finset.sum_eq_zero fun k hk => Nat.stirlingSecond_eq_zero_of_lt ?_)
      have := (Finset.mem_Ico.mp hk).1; omega
theorem bell_eq (n : ℕ) : bell n n = Nat.bell n := by
  rw [← touchard_one, ← bellPolynomial_eq]
  have h : ∀ m, bell n m = bellPolynomial n 1 m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => show bell n m + _ = bellPolynomial n 1 m + _ * 1 ^ (m + 1); rw [ih, one_pow, Nat.mul_one]
  exact h n

/- === Carmichael's function === -/
noncomputable def unitExponent (t : ℕ → Bool) (p e : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (p ^ Nat.sub e 1 * Nat.sub p 1)
    (Bool.rec (motive := fun _ => ℕ) (p ^ Nat.sub e 1 * Nat.sub p 1) (2 ^ Nat.sub e 2) (t e)) (Nat.beq p 2)
noncomputable def carmichaelWithin (l : ℕ → ℕ → ℕ) (t p : ℕ → Bool) (v : ℕ → ℕ → Bool) (n m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1
    (fun d s => Bool.rec (motive := fun _ => ℕ) s
      (Bool.rec (motive := fun _ => ℕ) s (l s (unitExponent t (d + 1) (exponentWithin n (d + 1) n))) (p (d + 1))) (v n (d + 1))) m
noncomputable def carmichaelOf (l : ℕ → ℕ → ℕ) (t p : ℕ → Bool) (v : ℕ → ℕ → Bool) (n : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (carmichaelWithin l t p v n n) 0 (Nat.beq n 0)
noncomputable def carmichael (n : ℕ) : ℕ := ArithmeticFunction.carmichael n
theorem unitExponent_eq (t : ℕ → Bool) (ht : ∀ e, t e = true ↔ Nat.le 3 e) (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    unitExponent t p e = carmichael (p ^ e) := by
  have h : unitExponent t p e = if p = 2 then (if t e = true then 2 ^ (e - 2) else p ^ (e - 1) * (p - 1)) else p ^ (e - 1) * (p - 1) :=
    (beq_rec ..).trans (by rw [rec_bool]; rfl)
  rw [h, carmichael]
  by_cases h2 : p = 2
  · subst h2
    rw [ite_eq_left rfl]
    by_cases h3 : 3 ≤ e
    · rw [ite_eq_left ((ht e).mpr h3), ArithmeticFunction.carmichael_two_pow_of_ne_two (by omega)]
    · rw [ite_eq_right (fun g => h3 ((ht e).mp g)), ArithmeticFunction.carmichael_two_pow_of_le_two (by omega)]; simp
  · rw [ite_eq_right h2, ArithmeticFunction.carmichael_pow_of_prime_ne_two e hp h2, Nat.totient_prime_pow hp (by omega)]
theorem exponentWithin_factorization (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime) : exponentWithin n p n = n.factorization p := by
  obtain ⟨h1, h2⟩ := exponentWithin_spec p hp.two_le n n (Nat.pos_of_ne_zero hn) le_rfl
  rw [hp.pow_dvd_iff_le_factorization hn] at h1 h2
  omega
theorem carmichael_eq (l : ℕ → ℕ → ℕ) (hl : ∀ a b, l a b = Nat.lcm a b) (t : ℕ → Bool) (ht : ∀ e, t e = true ↔ Nat.le 3 e)
    (p : ℕ → Bool) (hp : ∀ d, p d = true ↔ Nat.Prime d) (v : ℕ → ℕ → Bool) (hv : ∀ n d, v n d = true ↔ d ∣ n) (n : ℕ) :
    carmichaelOf l t p v n = carmichael n := by
  have h : carmichaelOf l t p v n = if n = 0 then 0 else carmichaelWithin l t p v n n := beq_rec ..
  rw [h]
  by_cases h0 : n = 0
  · subst h0; rw [ite_eq_left rfl]; rfl
  rw [ite_eq_right h0]
  have : NeZero n := ⟨h0⟩
  have key : ∀ m z, carmichaelWithin l t p v n m ∣ z ↔ ∀ d, d ≤ m → d.Prime → d ∣ n → carmichael (d ^ n.factorization d) ∣ z := by
    intro m z
    induction m with
    | zero => exact ⟨fun _ d h1 h2 => absurd h2.pos (by omega), fun _ => one_dvd z⟩
    | succ m ih =>
      have e : carmichaelWithin l t p v n (m + 1) = if v n (m + 1) = true then (if p (m + 1) = true then
          l (carmichaelWithin l t p v n m) (unitExponent t (m + 1) (exponentWithin n (m + 1) n)) else carmichaelWithin l t p v n m) else carmichaelWithin l t p v n m :=
        (rec_bool ..).trans (by rw [rec_bool]; rfl)
      rw [e]
      by_cases hd : m + 1 ∣ n ∧ (m + 1).Prime
      · obtain ⟨hd, hq⟩ := hd
        have hf : 1 ≤ n.factorization (m + 1) := (hq.dvd_iff_one_le_factorization h0).mp hd
        rw [ite_eq_left ((hv _ _).mpr hd), ite_eq_left ((hp _).mpr hq), hl, exponentWithin_factorization n _ h0 hq, unitExponent_eq t ht _ _ hq hf,
          Nat.lcm_dvd_iff, ih]
        constructor
        · rintro ⟨a, b⟩ d h1 h2 h3
          by_cases h4 : d = m + 1
          · subst h4; exact b
          · exact a d (by omega) h2 h3
        · exact fun a => ⟨fun d h1 => a d (by omega), a _ le_rfl hq hd⟩
      · have : (if v n (m + 1) = true then (if p (m + 1) = true then
            l (carmichaelWithin l t p v n m) (unitExponent t (m + 1) (exponentWithin n (m + 1) n)) else carmichaelWithin l t p v n m) else carmichaelWithin l t p v n m) =
            carmichaelWithin l t p v n m := by
          simp only [hv, hp]; split_ifs with a b
          · exact absurd ⟨a, b⟩ hd
          · rfl
          · rfl
        rw [this, ih]
        exact ⟨fun a d h1 h2 h3 => a d (by by_contra h4; exact hd (by rw [show m + 1 = d by omega]; exact ⟨h3, h2⟩)) h2 h3, fun a d h1 => a d (by omega)⟩
  rw [carmichael, ArithmeticFunction.carmichael_factorization n]
  refine Nat.dvd_antisymm ((key n _).mpr fun d _ h2 h3 => ?_) (Finset.lcm_dvd fun d hd => ?_)
  · exact Finset.dvd_lcm (f := fun p => ArithmeticFunction.carmichael (p ^ n.factorization p)) (Nat.mem_primeFactors.mpr ⟨h2, h3, h0⟩)
  · obtain ⟨h2, h3, _⟩ := Nat.mem_primeFactors.mp hd
    exact (key n _).mp dvd_rfl d (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h3) h2 h3

theorem naturalSign_zero (n : ℕ) (h : n = 0) : Int.ofNat 0 = Int.sign (Int.ofNat n) := by subst h; rfl
theorem naturalSign_positive (n : ℕ) (h : ¬ n = 0) : Int.ofNat 1 = Int.sign (Int.ofNat n) :=
  (Int.sign_eq_one_of_pos (show (0 : ℤ) < n by omega)).symm

end TypeTheory
