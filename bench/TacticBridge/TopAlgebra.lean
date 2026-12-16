import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

namespace BridgeExercise

theorem head_group {G : Type} [Group G] (x y : G) : x * (x⁻¹ * y) = y := by
  group

theorem head_abel {G : Type} [AddCommGroup G] (x y : G) : x + y - x = y := by
  abel

theorem head_field_simp {F : Type} [Field F] (x y : F) (hy : y ≠ 0) : (x / y) * y = x := by
  field_simp

theorem head_noncomm_ring {R : Type} [Ring R] (x y : R) : (x+y)*x = x*x + y*x := by
  noncomm_ring

end BridgeExercise
