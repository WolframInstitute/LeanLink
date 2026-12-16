import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace BridgeExercise

theorem head_positivity (x : ℤ) : 0 < x ^ 2 + 1 := by
  positivity

theorem head_linarith (x y : ℤ) (h : x + x ≤ y) (k : 0 < x) : x < y := by
  linarith

theorem head_exact_mod_cast (n m : ℕ) (h : n ≤ m) : (n : ℤ) ≤ m := by
  exact_mod_cast h

theorem head_ring (x y : ℤ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by
  ring

theorem head_norm_num : (32 : ℤ) * 47 = 1504 := by
  norm_num

theorem head_push_cast (n m : ℕ) : ((n + m : ℕ) : ℤ) = (n : ℤ) + m := by
  push_cast
  rfl

theorem head_nlinarith (x : ℤ) : 2 * x ≤ x ^ 2 + 1 := by
  nlinarith [sq_nonneg (x - 1)]

theorem head_gcongr (x y z : ℤ) (h : x ≤ y) : x + z ≤ y + z := by
  gcongr

theorem head_linear_combination (x y z : ℤ) (h : x = y) (k : y = z) : x - z = 0 := by
  linear_combination h + k

end BridgeExercise
