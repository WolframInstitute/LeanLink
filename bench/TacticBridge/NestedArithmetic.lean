import Mathlib.Tactic.Abel
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GRewrite
import Mathlib.Data.Fin.Basic

namespace BridgeExercise

theorem head_nested_abel (x y : Int) : x + y = y + x := by
  abel1

theorem head_nested_algebra (x y : Int) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by
  algebra

theorem head_nested_linarith (m n : Nat) (h : n ≤ m) : n < m + 1 := by
  linarith! [h]

theorem head_nested_fin (m : Fin 3) : m.val < 4 := by
  fin_omega

theorem head_nested_applyRewrite (p q : Prop) (h : p) (e : p → q) : q := by
  apply_rw [e] at h
  exact h

end BridgeExercise
