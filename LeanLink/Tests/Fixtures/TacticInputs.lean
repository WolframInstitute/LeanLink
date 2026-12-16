import Lean

open Lean Elab Tactic Meta

-- The elaborator returns a value directly, including inside another
-- tactic. Its local index is relevant to the type of the outer proof.
elab "chooseIndex " v:term : tactic => withMainContext do
  let value ← Term.elabTermAndSynthesize v none
  let goal ← getMainGoal
  goal.assign (← instantiateMVars value)

theorem dependentIndex {n : Nat} (i j : Fin n) (h : i.val = j.val) : i = j := by
  have e : @Eq (Fin n) (by chooseIndex i) j := by
    chooseIndex (Fin.ext h : @Eq (Fin n) (by chooseIndex i) j)
  exact e

theorem dependentArgument {α : Type} (P : α → Prop) (a : α) (h : P a) : P a := by
  exact (show P (by chooseIndex a) from h)

theorem ordinaryProof (p : Prop) (h : p) : p ∧ p := by
  constructor
  · assumption
  · exact h

theorem multistep {n : Nat} (i j : Fin n) (h : i.val = j.val) : i = j := by
  chooseIndex (Fin.ext h : @Eq (Fin n) (by refine id ?_; exact i) j)

theorem localValue {n : Nat} (i j : Fin n) (h : i.val = j.val) : i = j := by
  chooseIndex (Fin.ext h : @Eq (Fin n) (by let k := i; exact k) j)

theorem underBinder (α : Type) (P : α → Prop) (h : ∀ a, P a) : ∀ a, P a := by
  intro a
  exact (show P (by refine id ?_; exact a) from h a)

theorem linkedValues (α : Type) (P : α × α → Prop) (a b : α) (h : P (a,b)) : P (a,b) := by
  exact (show P (by refine (?_, ?_); exact a; exact b) from h)

theorem repeatedProof (P : Prop) (h : P) : P ∧ P := by
  exact And.intro (by exact h) (by exact h)

theorem repeatedValue (n : Nat) (P : Nat × Nat → Prop) (h : P (n,n)) : P (n,n) := by
  exact (show P ((by chooseIndex n), (by chooseIndex n)) from h)

theorem nestedArgument {n : Nat} (i j : Fin n) (h : i.val = j.val) : i = j := by
  chooseIndex (Fin.ext h : @Eq (Fin n) (by exact id (by chooseIndex i)) j)

theorem heterogeneous {n : Nat} (i : Fin n) (P : Fin n × Nat → Prop) (h : P (i,i.val)) : P (i,i.val) := by
  exact (show P (by refine (?_, ?_); exact i; exact (by chooseIndex i.val)) from h)
