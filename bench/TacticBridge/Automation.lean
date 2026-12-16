import Mathlib.Tactic.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Substs
import Mathlib.Tactic.WLOG
import Aesop

namespace BridgeExercise

theorem head_choose! (f : Nat → Nat) (h : ∀ i, ∃ n, f n = i) :
    ∃ g : Nat → Nat, ∀ i, f (g i) = i := by
  choose! g hg using h
  exact ⟨g, hg⟩

theorem head_interval_cases (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2) : n = 1 ∨ n = 2 := by
  interval_cases n <;> simp

theorem head_simp_all (p q : Prop) (h : p ↔ q) (hp : p) : q := by
  simp_all

theorem head_wlog (n m : Nat) : n ≤ m ∨ m ≤ n := by
  wlog h : n ≤ m generalizing n m
  · exact Or.inr (Nat.le_of_not_le h)
  exact Or.inl h

theorem head_lia (x y : Nat) (h : x < y) : 2 * x + 1 < 2 * y := by
  lia

theorem head_grind (f : Nat → Nat) (x y : Nat) (h : x = y) : f (f x) = f (f y) := by
  grind

theorem head_aesop (p q r : Prop) (hp : p) (e : p → q) (g : q → r) : q ∧ r := by
  aesop

theorem head_push_neg (p q : Prop) (hn : ¬(p ∨ q)) : ¬p ∧ ¬q := by
  push_neg at hn
  exact hn

theorem head_push (p q : Prop) (hn : ¬(p ∨ q)) : ¬p ∧ ¬q := by
  push Not at hn
  exact hn

theorem head_contrapose (p q : Prop) (h : ¬q → ¬p) : p → q := by
  contrapose
  exact h

theorem head_contrapose! (p q : Prop) (h : p → q) : ¬q → ¬p := by
  contrapose!
  exact h

theorem head_split (p : Prop) [Decidable p] : (if p then True else True) := by
  split <;> exact True.intro

theorem head_repeat (p q : Prop) (hp : p) (hq : q) : p ∧ (q ∧ p) := by
  repeat first | assumption | constructor

theorem head_fail_if_success (n : Nat) (h : n = 1) : 1 = n := by
  fail_if_success rfl
  exact h.symm

theorem head_subst_vars (x y z : Nat) (a : x = y) (b : y = z) : x = z := by
  subst_vars
  rfl

theorem head_trans (n m k : Nat) (a : n ≤ m) (b : m ≤ k) : n ≤ k := by
  trans m
  · exact a
  · exact b

end BridgeExercise
