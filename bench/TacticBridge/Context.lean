import Mathlib.Tactic.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

namespace BridgeExercise

theorem head_intros (p q : Prop) : p → q → q ∧ p := by
  intros hp hq
  exact ⟨hq, hp⟩

theorem head_revert (p q : Prop) (h : p) (e : p → q) : q := by
  revert h
  exact e

theorem head_assumption (p : Prop) (h : p) : p := by
  assumption

theorem head_suffices (p q : Prop) (h : p) (e : p → q) : q := by
  suffices hp : p from e hp
  exact h

theorem head_clear (p q : Prop) (unused : q) (h : p) : p := by
  clear unused
  exact h

theorem head_open : True := by
  open Classical in
    exact True.intro

theorem head_by_contra! (p : Prop) (h : ¬¬p) : p := by
  by_contra! hp
  exact h hp

theorem head_tauto (p q : Prop) : p ∨ q → ¬p → q := by
  tauto

theorem head_trivial : True := by
  trivial

theorem head_infer_instance : Nonempty Nat := by
  infer_instance

theorem head_exfalso (p q : Prop) (hp : p) (hn : ¬p) : q := by
  exfalso
  exact hn hp

theorem head_replace (p q : Prop) (h : p) (e : p → q) : q := by
  replace h := e h
  exact h

theorem head_left (p q : Prop) (h : p) : p ∨ q := by
  left
  exact h

theorem head_right (p q : Prop) (h : q) : p ∨ q := by
  right
  exact h

theorem head_match (p q : Prop) (h : p ∨ q) : q ∨ p := by
  match h with
  | Or.inl hp => exact Or.inr hp
  | Or.inr hq => exact Or.inl hq

theorem head_try (p : Prop) (h : p) : p := by
  try constructor
  exact h

theorem head_set_option (p : Prop) : p → p := by
  set_option maxRecDepth 1024 in
    intro hp
    exact hp

theorem head_run_tac (p : Prop) (hp : p) : p := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| assumption))

end BridgeExercise
