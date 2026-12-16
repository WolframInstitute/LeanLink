import Mathlib.Tactic.Basic
import Mathlib.Tactic.Cases
import Mathlib.Tactic.CasesM
import Mathlib.Tactic.CongrExclamation
import Mathlib.Tactic.CongrM
import Mathlib.Tactic.Conv
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Subsingleton
import Mathlib.Tactic.TFAE
import Mathlib.Tactic.Use
import Mathlib.Tactic.SimpIntro
import Mathlib.Tactic.ByCases

namespace BridgeExercise

theorem head_rename_i (p : Prop) (_ : p) : p := by
  rename_i h
  exact h

theorem head_induction' (n : Nat) : 0 + n = n := by
  induction' n with n ih
  · rfl
  · exact congrArg Nat.succ ih

theorem head_cases' (p q : Prop) (h : p ∨ q) : q ∨ p := by
  cases' h with hp hq
  · exact Or.inr hp
  · exact Or.inl hq

theorem head_cases_type (p q : Prop) (h : p ∧ q) : q ∧ p := by
  cases_type And
  constructor <;> assumption

theorem head_convert! (f : Nat → Prop) (h : f 0) : f (0 + 0) := by
  convert! h

theorem head_convert_to (x y : Nat) (h : x = y) (f : Nat → Prop) (hx : f x) : f y := by
  convert_to f x using 1
  · exact h.symm
  · exact hx

theorem head_conv (n : Nat) : 0 + n = n := by
  conv => lhs; rw [Nat.zero_add]

theorem head_subsingleton (p : Prop) (a b : p) : a = b := by
  subsingleton

theorem head_tfae_have (p q : Prop) (h : p ↔ q) : List.TFAE [p, q] := by
  tfae_have 1 → 2 := h.mp
  tfae_have 2 → 1 := h.mpr
  tfae_finish

theorem head_congr! (f : Nat → Nat) (x y : Nat) (h : x = y) : f (x + 1) = f (y + 1) := by
  congr! 2

theorem head_congrm (f : Nat → Nat) (x y : Nat) (h : x = y) : f (x + 1) = f (y + 1) := by
  congrm f ($h + 1)

theorem head_repeat' (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  repeat' first | assumption | constructor

theorem head_refine' (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  refine' And.intro _ _
  · exact hp
  · exact hq

theorem head_fapply (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  fapply And.intro
  · exact hp
  · exact hq

theorem head_apply_assumption (p q : Prop) (h : p → q) (hp : p) : q := by
  apply_assumption
  exact hp

theorem head_apply_rules (p q r : Prop) (a : p) (b : p → q) (c : q → r) : r := by
  apply_rules [a, b, c]

theorem head_absurd (p q : Prop) (h : p) (hn : ¬p) : q := by
  absurd h
  exact hn

theorem head_use (n : Nat) : ∃ k : Nat, k = n := by
  use n

theorem head_use! (n : Nat) : ∃ k : Nat, k = n ∧ k = n := by
  use! n

theorem head_by_cases! (p : Prop) : ¬p ∨ p := by
  by_cases! hp : p
  · exact Or.inr hp
  · exact Or.inl hp

theorem head_simp_intro : ∀ n : Nat, 0 + n = n := by
  simp_intro n

theorem head_exists (n : Nat) : ∃ k : Nat, k = n := by
  exists n

end BridgeExercise
