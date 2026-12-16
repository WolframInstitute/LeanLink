import Mathlib.Tactic.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Conv
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.SplitIfs

namespace BridgeExercise

theorem head_intro (p : Prop) : p → p := by
  intro hp
  exact hp

theorem head_have (p q : Prop) (h : p) (f : p → q) : q := by
  have hp := h
  exact f hp

theorem head_obtain (p q : Prop) (h : p ∧ q) : q := by
  obtain ⟨_, hq⟩ := h
  exact hq

theorem head_refine (a : Nat) : ∃ n : Nat, n = a := by
  refine ⟨?_, ?_⟩
  · exact a
  · rfl

theorem head_first (p q : Prop) (hp : p) : p ∨ q := by
  first | right; assumption | left; assumption

theorem head_funext (f g : Nat → Nat) (h : ∀ i, f i = g i) : f = g := by
  funext i
  exact h i

theorem head_apply (p q : Prop) (h : p) (f : p → q) : q := by
  apply f
  assumption

theorem head_classical (p : Prop) : p ∨ ¬p := by
  classical
  by_cases h : p
  · exact Or.inl h
  · exact Or.inr h

theorem head_rintro (p q : Prop) : p ∧ q → q ∧ p := by
  rintro ⟨hp, hq⟩
  exact ⟨hq, hp⟩

theorem head_by_contra (p : Prop) (h : ¬¬p) : p := by
  by_contra hp
  exact h hp

theorem head_let (x : Nat) : ∃ n, n = x := by
  let k := x
  exact ⟨k, rfl⟩

theorem head_haveI (p : Prop) (h : p) : p := by
  haveI : Fact p := ⟨h⟩
  exact Fact.out

theorem head_rcases (p q : Prop) (h : p ∨ q) : q ∨ p := by
  rcases h with hp | hq
  · right; exact hp
  · left; exact hq

theorem head_by_cases (p : Prop) [Decidable p] : p ∨ ¬p := by
  by_cases h : p <;> simp [h]

theorem head_constructor (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  case right => exact hq
  case left => exact hp

theorem head_exact (p : Prop) (h : p) : p := by
  exact h

theorem head_letI (p : Prop) (h : p) : p := by
  letI : Fact p := ⟨h⟩
  exact Fact.out

theorem head_choose (P : Nat → Nat → Prop) (h : ∀ x, ∃ y, P x y) : ∃ f : Nat → Nat, ∀ x, P x (f x) := by
  choose f hf using h
  exact ⟨f, hf⟩

theorem head_cases (p q : Prop) (h : p ∧ q) : p := by
  cases h with
  | intro hp _ => exact hp

theorem head_split_ifs (p : Prop) [Decidable p] (x : Nat) : (if p then x else x) = x := by
  split_ifs <;> rfl

end BridgeExercise
