import Lean

namespace BridgeExercise

theorem head_all_goals (p : Prop) (h : p) : p ∧ p := by
  constructor
  all_goals assumption

theorem head_any_goals (p : Prop) (h : p) : p ∧ True := by
  constructor
  any_goals assumption
  trivial

theorem head_case (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  case right => exact hq
  case left => exact hp

theorem head_case' (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  case' right => exact hq
  exact hp

theorem head_rotate_left (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  exact hr
  exact hp
  exact hq

theorem head_rotate_right (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  rotate_right
  exact hq
  exact hp

theorem head_focus (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  focus exact hp
  next => exact hq

theorem head_repeat1' (p : Prop) (h : p) : p ∧ p ∧ p := by
  repeat1' constructor
  all_goals exact h

theorem head_with_unfolding_none (p : Prop) (h : p) : p := by
  with_unfolding_none exact h

theorem head_with_implicit (p : Prop) (h : p) : p := by
  with_implicit exact h

theorem head_show_term (n : Nat) : 0 + n = n := by
  show_term simp

theorem head_refine_lift (p q : Prop) (h : p) (g : p → q) : q := by
  refine_lift g ?_
  exact h

theorem head_refine_lift' (p : Prop) (h : p) : p ∧ p := by
  refine_lift' And.intro _ _
  all_goals exact h

theorem head_done (p : Prop) (h : p) : p := by
  skip
  first | fail "backtrack" | exact h
  done

end BridgeExercise
