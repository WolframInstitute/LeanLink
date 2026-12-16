import Mathlib.Tactic.Basic
import Batteries.Tactic.Congr
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.Cases

namespace BridgeExercise

def count : Nat → Nat
  | 0 => 0
  | n + 1 => count n + 1

theorem head_fun_cases (n : Nat) : count n = 0 ∨ count n ≠ 0 := by
  fun_cases count n <;> simp

theorem head_fun_induction (n : Nat) : count n = n := by
  fun_induction count n <;> simp_all

theorem head_rcongr (x y : Nat) (h : x = y) (f : Nat → Nat) : f (Nat.succ x) = f (Nat.succ y) := by
  rcongr

theorem head_ac_nf (a b c : Nat) : a + b + c = c + (a + b) := by
  ac_nf

theorem head_unfold_projs (x : Nat) : x + 0 = x := by
  unfold_projs
  rfl

end BridgeExercise
