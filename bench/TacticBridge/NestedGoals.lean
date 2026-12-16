import Lean
import Batteries.Tactic.Init
import Batteries.Tactic.GeneralizeProofs
import Batteries.Tactic.PermuteGoals
import Batteries.Tactic.SeqFocus

namespace BridgeExercise

theorem head_nested_exacts (p q : Prop) (h : p) (i : q) : p ∧ q := by
  constructor
  exacts [h, i]

theorem head_nested_swap (p q : Prop) (h : p) (i : q) : p ∧ q := by
  constructor
  swap
  exact i
  exact h

theorem head_nested_seq (p q : Prop) (h : p) (i : q) : q ∧ p := by
  constructor <;> [exact i; exact h]

theorem head_nested_map (p q : Prop) (h : p) (i : q) : p ∧ q := by
  constructor
  map_tacs [exact h; exact i]

theorem head_nested_address (p q : Prop) (h : p) (i : q) : p ∧ q := by
  constructor
  on_goal 2 => exact i
  exact h

theorem head_nested_solve (p : Prop) (h : p) : p := by
  solve | fail | exact h

theorem head_nested_if (n : Nat) : n = 0 ∨ n ≠ 0 := by
  if e : n = 0 then exact Or.inl e else exact Or.inr e

theorem head_nested_generalize (n : Nat) (h : n < n + 1) :
    (⟨n, h⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := by
  generalize_proofs
  rfl

end BridgeExercise
