import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Basic
import Mathlib.Tactic.SplitIfs

namespace BridgeExercise

theorem head_parenthesized (p : Prop) (h : p) : p := by
  (exact h)

theorem head_bullet (p : Prop) (h : p) : p := by
  · exact h

theorem head_nestedSplits (m n : Nat) :
    (if m < n then m else n) = if n ≤ m then n else m := by
  split_ifs with h k k <;> omega

theorem head_successorBranches {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h k k <;> simp_all [Fin.lt_def]

theorem head_inlineIndex {n : Nat} (i j : Fin n) (h : i.val = j.val) : i = j := by
  have e : (by exact i : Fin n) = j := by
    exact (Fin.ext h : (by exact i : Fin n) = j)
  exact e

end BridgeExercise
