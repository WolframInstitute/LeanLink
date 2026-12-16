import Batteries.Tactic.Congr
import Mathlib.Tactic.Basic
import Mathlib.Tactic.ApplyAt
import Mathlib.Tactic.ApplyWith
import Mathlib.Tactic.ClearExclamation
import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.CasesM
import Mathlib.Tactic.Have
import Mathlib.Tactic.RSuffices
import Mathlib.Tactic.Rename
import Mathlib.Tactic.Replace

namespace BridgeExercise

theorem head_nested_rwa (n m : Nat) (e : n = m) (h : n = 0) : m = 0 := by
  rwa [e] at h

theorem head_nested_using (n m : Nat) (e : n = m) : 0 + n = m := by
  simpa using! e

theorem head_nested_simpa (n m : Nat) (e : n = m) : 0 + n = m := by
  simpa! only [Nat.zero_add] using e

theorem head_nested_have (p : Prop) (h : p) : p := by
  have h' : p
  · exact h
  exact h'

theorem head_nested_suffices (p : Prop) (h : p) : p := by
  suffices h' : p
  · exact h'
  exact h

theorem head_nested_let (p : Prop) (h : p) : p := by
  let k : p
  · exact h
  exact k

theorem head_nested_letPrime (n : Nat) : n = n := by
  let' k := n
  exact Eq.refl k

theorem head_nested_replace (p q : Prop) (h : p) (f : p → q) : q := by
  replace h : q
  · exact f h
  exact h

theorem head_nested_rename (p : Prop) (h : p) : p := by
  rename' h => hp
  exact hp

theorem head_nested_rsuffices (p q : Prop) (h : p ∧ q) : p := by
  rsuffices ⟨hp, _⟩ : p ∧ q
  · exact hp
  exact h

theorem head_nested_apply (p q : Prop) (h : p) (f : p → q) : q := by
  apply f at h
  exact h

theorem head_nested_config (p q : Prop) (h : p) (f : p → q) : q := by
  apply (config := { synthAssignedInstances := false }) f
  exact h

theorem head_nested_cases (p q : Prop) (h : p ∧ q) : q := by
  casesm* _ ∧ _, _ ∨ _
  assumption

theorem head_nested_congr (f g : Nat → Nat) (h : f = g) : (fun x => f x) = fun x => g x := by
  congr with x

theorem head_nested_clear (p q : Prop) (h : p) (_hq : q) : p := by
  clear * - h
  assumption

theorem head_nested_clearAll (p q : Prop) (h : p) (_hq : q) : p := by
  clear! _hq
  exact h

end BridgeExercise
