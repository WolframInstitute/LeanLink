/- TypeTheory's SquaresR, transcribed, counts the tuples of integers whose squares add up to a number; its square root is
found by Newton's iteration. -/
import Mathlib.Data.Nat.Sqrt
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.BigOperators.Fin
import Bernoulli

namespace TypeTheory

noncomputable def boundFrom (n t : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x + 1)
    (fun _ iterate x => Bool.rec (motive := fun _ => ℕ) (iterate (quotient (x + quotient n x) 2)) (x + 1) (Nat.ble (x * x) n)) t
theorem boundFrom_eq (n t : ℕ) : ∀ x, Nat.sqrt n ≤ x → x ≤ Nat.sqrt n + t → boundFrom n t x = Nat.sqrt n + 1 := by
  induction t with
  | zero => intro x h1 h2; show x + 1 = _; omega
  | succ t ih =>
    intro x h1 h2
    show Bool.rec (motive := fun _ => ℕ) (boundFrom n t (quotient (x + quotient n x) 2)) (x + 1) (Nat.ble (x * x) n) = _
    cases hb : Nat.ble (x * x) n
    · have h : n < x * x := by
        rcases Nat.lt_or_ge n (x * x) with h | h
        · exact h
        · rw [Nat.ble_eq_true_of_le h] at hb; exact absurd hb (by decide)
      have hx : 0 < x := by rcases Nat.eq_zero_or_pos x with rfl | h' <;> omega
      show boundFrom n t (quotient (x + quotient n x) 2) = _
      rw [quotient_eq, quotient_eq]
      have q1 : n / x < x := Nat.div_lt_of_lt_mul h
      have q2 : n < (n / x + 1) * x := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ n hx
      have q3 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have q4 : 2 * Nat.sqrt n ≤ x + n / x := by
        by_contra hc
        have hc : x + (n / x + 1) ≤ 2 * Nat.sqrt n := by omega
        generalize n / x + 1 = y at q2 hc
        generalize Nat.sqrt n = s at q3 hc
        zify at q2 q3 hc
        nlinarith [sq_nonneg ((x : ℤ) - y), sq_nonneg ((x : ℤ) - s)]
      exact ih _ (by omega) (by omega)
    · have h : x * x ≤ n := Nat.le_of_ble_eq_true hb
      show x + 1 = _
      have := Nat.le_sqrt.mpr h; omega
theorem squareRoot_eq (n : ℕ) : Nat.sub (boundFrom n n n) 1 = Nat.sqrt n := by
  rw [boundFrom_eq n n n (Nat.sqrt_le_self n) (by omega)]; rfl

noncomputable def squaresWithin (d : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun n => Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq n 0))
    (fun _ previous n => Nat.rec (motive := fun _ => ℕ) (previous n) (fun k count => count + 2 * previous (Nat.sub n ((k + 1) ^ 2))) (Nat.sub (boundFrom n n n) 1)) d
/-- The number of ways to write n as an ordered sum of d squares of integers; 0 ways for d = 0, as in Wolfram. -/
noncomputable def squareTuples (d n : ℕ) : ℕ := Nat.card {v : Fin d → ℤ // ∑ i, v i ^ 2 = (n : ℤ)}
noncomputable def squaresCount (d n : ℕ) : ℕ := if d = 0 then 0 else squareTuples d n
instance squareTuples_finite (d n : ℕ) : Finite {v : Fin d → ℤ // ∑ i, v i ^ 2 = (n : ℤ)} := by
  show Finite ↥{v : Fin d → ℤ | ∑ i, v i ^ 2 = (n : ℤ)}
  refine Set.finite_coe_iff.mpr (Set.Finite.subset (Set.finite_Icc (fun _ : Fin d => -(n : ℤ)) (fun _ => (n : ℤ))) fun v hv => ?_)
  have h : ∀ i, v i ^ 2 ≤ n := fun i => by
    rw [← show ∑ i, v i ^ 2 = (n : ℤ) from hv]
    exact Finset.single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact ⟨fun i => by have := h i; show -(n : ℤ) ≤ v i; nlinarith [sq_nonneg (v i + 1)], fun i => by have := h i; show v i ≤ (n : ℤ); nlinarith [sq_nonneg (v i - 1)]⟩
theorem sum_symmetric (g : ℤ → ℕ) (hg : ∀ x, g (-x) = g x) (s : ℕ) :
    ∑ x ∈ Finset.Icc (-(s : ℤ)) s, g x = Nat.rec (motive := fun _ => ℕ) (g 0) (fun k count => count + 2 * g ((k : ℤ) + 1)) s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have e : Finset.Icc (-((s + 1 : ℕ) : ℤ)) ((s + 1 : ℕ) : ℤ) = insert ((s : ℤ) + 1) (insert (-((s : ℤ) + 1)) (Finset.Icc (-(s : ℤ)) s)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [e, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega), Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, hg]
    show _ = _ + 2 * g ((s : ℤ) + 1)
    ring
theorem squareTuples_zero (n : ℕ) : squareTuples 0 n = if n = 0 then 1 else 0 := by
  rw [squareTuples]
  by_cases h : n = 0
  · subst h; rw [ite_eq_left rfl]
    have : Unique {v : Fin 0 → ℤ // ∑ i, v i ^ 2 = ((0 : ℕ) : ℤ)} := ⟨⟨⟨fun i => i.elim0, by simp⟩⟩, fun v => Subtype.ext (funext fun i => i.elim0)⟩
    exact Nat.card_unique
  · rw [ite_eq_right h]
    have : IsEmpty {v : Fin 0 → ℤ // ∑ i, v i ^ 2 = (n : ℤ)} := ⟨fun v => h (by have := v.2; simp at this; omega)⟩
    exact Nat.card_of_isEmpty
theorem squareTuples_succ (d n : ℕ) : squareTuples (d + 1) n = ∑ x ∈ Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n), squareTuples d (n - x.natAbs ^ 2) := by
  have small : ∀ x : ℤ, x ∈ Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n) ↔ x.natAbs ^ 2 ≤ n := fun x => by
    rw [Finset.mem_Icc, _root_.pow_two, ← Nat.le_sqrt]; omega
  rw [squareTuples, ← Finset.sum_coe_sort]
  simp only [squareTuples]
  rw [← Nat.card_sigma]
  have cast : ∀ x : ℤ, x.natAbs ^ 2 ≤ n → ((n - x.natAbs ^ 2 : ℕ) : ℤ) = n - x ^ 2 := fun x h => by
    rw [Nat.cast_sub h]; push_cast; rw [sq_abs]
  refine Nat.card_congr ⟨fun v => ⟨⟨v.1 0, ?_⟩, ⟨fun i => v.1 i.succ, ?_⟩⟩, fun w => ⟨Fin.cons w.1.1 w.2.1, ?_⟩, fun v => ?_, fun w => ?_⟩
  · have h := v.2; rw [Fin.sum_univ_succ] at h
    have h0 : 0 ≤ ∑ i : Fin d, v.1 i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [small]; zify; rw [sq_abs]; linarith
  · have h := v.2; rw [Fin.sum_univ_succ] at h
    have h0 : 0 ≤ ∑ i : Fin d, v.1 i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [cast _ (by zify; rw [sq_abs]; linarith)]; linarith
  · rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [w.2.2, cast _ ((small _).mp w.1.2)]; ring
  · exact Subtype.ext (Fin.cons_self_tail v.1)
  · rfl
theorem squaresWithin_eq (d : ℕ) : ∀ n, squaresWithin d n = squareTuples d n := by
  induction d with
  | zero => intro n; rw [squareTuples_zero]; exact beq_rec n 0 0 1
  | succ d ih =>
    intro n
    show Nat.rec (motive := fun _ => ℕ) (squaresWithin d n) (fun k count => count + 2 * squaresWithin d (Nat.sub n ((k + 1) ^ 2))) (Nat.sub (boundFrom n n n) 1) = _
    rw [squareRoot_eq, squareTuples_succ, sum_symmetric (fun x => squareTuples d (n - x.natAbs ^ 2)) (fun x => by simp only [Int.natAbs_neg])]
    simp only [ih]
    rfl
theorem squaresCount_eq (d n : ℕ) : Bool.rec (motive := fun _ => ℕ) (squaresWithin d n) 0 (Nat.beq d 0) = squaresCount d n := by
  rw [beq_rec, squaresWithin_eq, squaresCount]
noncomputable def integerSquaresCount (d : ℕ) (x : ℤ) : ℕ := if x < 0 then 0 else squaresCount d x.natAbs
theorem integerSquaresCount_negative (d : ℕ) (x : ℤ) (h : less x (Int.ofNat 0)) : 0 = integerSquaresCount d x := (ite_eq_left (show x < 0 from h)).symm
theorem integerSquaresCount_nonnegative (d : ℕ) (x : ℤ) (h : ¬ less x (Int.ofNat 0)) : squaresCount d x.natAbs = integerSquaresCount d x := (ite_eq_right (show ¬ x < 0 from h)).symm

end TypeTheory
