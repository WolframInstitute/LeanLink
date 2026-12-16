import Mathlib.Tactic.Basic
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.DepRewrite
import Mathlib.Tactic.Peel
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.WLOG

namespace BridgeExercise

theorem head_with_reducible_and_instances (n : Nat) : n = n := by
  with_reducible_and_instances rfl

theorem head_with_reducible (n : Nat) : n = n := by
  with_reducible rfl

theorem head_clear_value (n : Nat) : n = n :=
  let x := n
  show x = x from by
    clear_value x
    rfl

theorem head_clear_aux_decl (p : Prop) (h : p) : p := by
  clear_aux_decl
  exact h

theorem head_simp! (n : Nat) : 0 + n = n := by
  simp!

theorem head_simpa! (n : Nat) : 0 + n = n := by
  simpa! using (rfl : n = n)

theorem head_simp_all! (p q : Prop) (h : p ↔ q) (hp : p) : q := by
  simp_all!

theorem head_apply_fun (n m : Nat) (h : n = m) : Nat.succ n = Nat.succ m := by
  apply_fun Nat.succ at h
  exact h

theorem head_cbv : (fun x : Nat => x + 2) 5 = 7 := by
  cbv

theorem head_rw! (n : Nat) : 0 + n = n := by
  rw! [Nat.zero_add]
  rfl

theorem head_injections (n m : Nat) (h : some (some n) = some (some m)) : n = m := by
  injections

theorem head_solve_by_elim (p q r : Prop) (h : p → q) (g : q → r) (a : p) : r := by
  solve_by_elim

theorem head_iterate (p q : Prop) : p → q → p := by
  iterate 2 intro
  assumption

theorem head_rfl' (n : Nat) : n + 0 = n := by
  rfl'

theorem head_peel (p q : Nat → Prop) (f : ∀ n, p n → q n) (h : ∀ n, p n) : ∀ n, q n := by
  peel h with n hn
  exact f n hn

theorem head_introv (p : Nat → Prop) : ∀ x, p x → p x := by
  introv h
  exact h

theorem head_and_intros (p q : Prop) (hp : p) (hq : q) : p ∧ (q ∧ p) := by
  and_intros <;> assumption

theorem head_specialize (p : Nat → Prop) (h : ∀ n, p n) : p 3 := by
  specialize h 3
  exact h

theorem head_if (p : Prop) : p ∨ ¬p := by
  if hp : p then exact Or.inl hp else exact Or.inr hp

theorem head_as_aux_lemma (p : Prop) (hp : p) : p := by
  as_aux_lemma => exact hp

theorem head_wlog! (n m : Nat) : n ≤ m ∨ m ≤ n := by
  wlog! h : n ≤ m generalizing n m
  · exact Or.inr (Nat.le_of_lt h)
  exact Or.inl h

theorem head_have' (p : Prop) (hp : p) : p := by
  have' a : p := hp
  exact a

theorem head_eta_expand (f : Nat → Nat) : f = f := by
  eta_expand
  rfl

theorem head_unhygienic (p : Prop) : p → p := by
  unhygienic intro
  assumption

end BridgeExercise
