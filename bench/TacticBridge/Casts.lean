import Mathlib.Tactic.Lift
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Order
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.NthRewrite

namespace BridgeExercise

theorem head_lift (z : ℤ) (hz : 0 ≤ z) : ∃ n : ℕ, (n : ℤ) = z := by
  lift z to ℕ using hz
  exact ⟨z, rfl⟩

theorem head_zify (n m : ℕ) (h : n < m) : 1 + n ≤ m := by
  zify at *
  linarith

theorem head_qify (n m : ℤ) (h : n < m) : n + 3 < m + 3 := by
  qify at *
  linarith

theorem head_rify (n m : ℕ) (h : n ≤ m) : n + n ≤ 2 * m := by
  rify at *
  linarith

theorem head_rw_mod_cast (n m : ℕ) (h : (n : ℤ) = (m : ℤ)) : n + 2 = m + 2 := by
  rw_mod_cast [h]

theorem head_bound (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < x + y := by
  bound

theorem head_order {α : Type} [PartialOrder α] (x y z : α) (h : x ≤ y) (k : y ≤ z) : x ≤ z := by
  order

theorem head_grw (x y z : Nat) (h : x ≤ y) : x + z ≤ y + z := by
  grw [h]

theorem head_grewrite (x y z : Nat) (h : x ≤ y) : x + z ≤ y + z := by
  grewrite [h]
  exact le_rfl

theorem head_nth_grw (x y : Nat) (h : x ≤ y) : x + x ≤ y + x := by
  nth_grw 1 [h]

end BridgeExercise
