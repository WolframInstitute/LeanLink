import Lean

namespace BridgeExercise

def nestedIdentity (n : Nat) := n

theorem head_nested_enter (n m : Nat) (h : n = m) : Nat.succ n = Nat.succ m := by
  conv =>
    lhs
    enter [1]
    rw [h]

theorem head_nested_arg (n m : Nat) (h : n = m) : Nat.succ n = Nat.succ m := by
  conv =>
    rhs
    arg 1
    erw [← h]

theorem head_nested_convRepeat (n : Nat) : 0 + (0 + n) = n := by
  conv =>
    lhs
    repeat rw [Nat.zero_add]

theorem head_nested_convCongr (n : Nat) : n + 0 = n := by
  conv =>
    congr
    · simp [Nat.add_zero]
    · rfl

theorem head_nested_unfold (n : Nat) : nestedIdentity n = n := by
  conv =>
    lhs
    unfold nestedIdentity

end BridgeExercise
