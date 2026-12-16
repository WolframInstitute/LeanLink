import Mathlib.Tactic.Basic
import Mathlib.Tactic.Conv
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic

namespace BridgeExercise

def aliasNat (n : Nat) := n

theorem head_rw (n m : Nat) (h : n = m) : Nat.succ n = Nat.succ m := by
  rw [h]

theorem head_simp (n : Nat) : 0 + n = n := by
  simp

theorem head_omega (n m : Nat) (h : n < m) : n + 1 ≤ m := by
  omega

theorem head_unfold (n : Nat) : aliasNat n = n := by
  unfold aliasNat
  rfl

theorem head_ext (a b : Nat × Nat) (h : a.1 = b.1) (k : a.2 = b.2) : a = b := by
  ext <;> assumption

theorem head_simpa (n m : Nat) (h : n = m) : 0 + n = m := by
  simpa using h

theorem head_show (n : Nat) : aliasNat n = n := by
  show n = n
  rfl

theorem head_induction (n : Nat) : 0 + n = n := by
  induction n with
  | succ k ih => exact congrArg Nat.succ ih
  | zero => rfl

theorem head_change (n : Nat) : aliasNat n = n := by
  change n = n
  rfl

theorem head_subst (n m : Nat) (h : n = m) : m = n := by
  subst m
  rfl

theorem head_calc (n m k : Nat) (h : n = m) (g : m = k) : n = k := by
  calc n = m := by exact h
       _ = k := by exact g

theorem head_set (n : Nat) : ∃ m, m = n + 1 := by
  set k := n + 1 with hk
  exact ⟨k, hk⟩

theorem head_with_unfolding_all (n : Nat) : aliasNat n = n := by
  with_unfolding_all rfl

theorem head_rwa (n m : Nat) (h : n = m) (p : Nat → Prop) (hp : p m) : p n := by
  rwa [h]

theorem head_decide : (2 : Nat) + 2 = 4 := by
  decide

theorem head_conv_lhs (n m : Nat) (h : n = m) : n + n = m + n := by
  conv_lhs => lhs; rw [h]

theorem head_fin_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> decide

end BridgeExercise
