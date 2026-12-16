import Lean

namespace BridgeExercise

theorem head_expose_names (p : Prop) (_ : p) : p := by
  expose_names
  assumption

theorem head_rename (p : Prop) (_ : p) : p := by
  rename p => h
  exact h

theorem head_extract_lets (n : Nat) : (let a := n + 2; a) = n + 2 := by
  extract_lets m
  rfl

theorem head_lift_lets (n : Nat) : Nat.succ (let a := n + 2; a) = n + 3 := by
  lift_lets
  rfl

theorem head_let_to_have (p : Prop) (h : p) : (let _a := h; p) := by
  let_to_have
  exact h

theorem head_contradiction (p : Prop) (h : p) (nh : ¬p) : False := by
  contradiction

theorem head_false_or_by_contra (p : Prop) (h : ¬¬p) : p := by
  false_or_by_contra
  exact h ‹¬p›

theorem head_nofun (p : Prop) : False → p := by
  nofun

theorem head_nomatch (p : Prop) (h : False) : p := by
  nomatch h

theorem head_apply_rfl (p : Prop) : p ↔ p := by
  apply_rfl

theorem head_eq_refl (n : Nat) : n + 0 = n := by
  eq_refl

theorem head_constructor! (p : Prop) (h : p) : p ∧ p := by
  constructor! <;> assumption

theorem head_subst_eqs (i j k : Nat) (h : i = j) (g : j = k) : i = k := by
  subst_eqs
  rfl

theorem head_symm_saturate (i j : Nat) (h : i = j) : j = i := by
  symm_saturate
  assumption

theorem head_assumption_mod_cast (i j : Nat) (h : i = j) : (i : Int) = j := by
  assumption_mod_cast

theorem head_apply_mod_cast (i j : Nat) (h : (i : Int) = j) : i = j := by
  apply_mod_cast h

end BridgeExercise
