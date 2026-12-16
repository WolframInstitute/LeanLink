import Lean
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic.Ring

namespace BridgeExercise

theorem head_nested_toFinite (s : Set (Fin 2)) : s.Finite := by
  toFinite_tac

theorem head_nested_aesopCat (p : Prop) (h : p) : p := by
  aesop_cat

theorem head_nested_autoParam (p : Prop) (h : p) : p := by
  cat_disch

theorem head_nested_bounded {α : Type} [Preorder α] [OrderTop α] (f : Filter α) :
    f.IsBounded (· ≤ ·) := by
  isBoundedDefault

theorem head_nested_ifSimple (n : Nat) : n = 0 ∨ n ≠ 0 := by
  if n = 0 then exact Or.inl (by assumption) else exact Or.inr (by assumption)

theorem head_nested_simpaBang (n m : Nat) (h : n = m) : 0 + n = m := by
  simpa! only [Nat.zero_add] using! h

theorem head_nested_trace (p : Prop) (h : p) : p := by
  trace_state
  exact h

-- This location syntax remains in the original corpus.
theorem head_nested_rwaMultiple (n m : Nat) (h : n = m) (this : n = 0) : n = 0 := by
  rwa [h] at this ⊢

def selfMap (n : Nat) := n

theorem head_nested_delta (n : Nat) : selfMap n = n := by
  conv =>
    lhs
    delta selfMap

theorem head_nested_ext : (fun x : Nat => 0 + x) = fun x => x := by
  conv =>
    lhs
    ext x
    rw [Nat.zero_add]

theorem head_nested_convRing (n : Nat) : n + n = n * 2 := by
  conv =>
    lhs
    ring_nf

end BridgeExercise
