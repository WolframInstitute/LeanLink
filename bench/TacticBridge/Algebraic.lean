import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BridgeExercise

theorem head_field (x : ℚ) (hx : x ≠ 0) : x / x = 1 := by
  field

theorem head_ring_nf! (x : ℤ) : 2 * x = x + x := by
  ring_nf!

theorem head_ring! (x y : ℤ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by
  ring!

theorem head_nlinarith! (x : ℤ) : 0 ≤ x * x := by
  nlinarith!

theorem head_grobner (x y : ℤ) (h : x * y = 1) : x * (y * y) = y := by
  grobner

end BridgeExercise
