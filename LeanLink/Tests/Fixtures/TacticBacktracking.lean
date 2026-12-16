import Lean

macro "combine_test" : tactic => `(tactic| (constructor; exact True.intro; exact True.intro))

macro "twice_test " t:tactic : tactic => `(tactic| (constructor <;> $t))

theorem generated : True ∧ True := by
  combine_test

theorem supplied (p : Prop) (h : p) : p ∧ p := by
  twice_test exact h

theorem failedTry (p : Prop) (h : p) : p := by
  try
    exfalso
    fail
  exact h

theorem retryFirst (a b : Prop) (p : a) (q : b) : a ∧ b := by
  first
  | apply And.intro
    · exact p
    · fail
  | exact ⟨p, q⟩

theorem failedRefl (n : Nat) : 0 + n = n := by
  try (exfalso; fail)
  simp

theorem rollbackMixed (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  all_goals try (apply False.elim; fail)
  · exact hp
  · exact hq

open Lean Elab Tactic in
-- Like linarith's internal arithmetic checks, the results need not have
-- distinct occurrences in the final assignment. Only the last is used.
elab "check_pair" : tactic => withMainContext do
  let g ← getMainGoal
  let rest := (← getGoals).drop 1
  let mut result := mkConst ``True.intro
  for _ in [:2] do
    let aux ← Meta.mkFreshExprMVar (mkConst ``True) .syntheticOpaque
    setGoals [aux.mvarId!]
    evalTactic (← `(tactic| exact True.intro))
    result ← instantiateMVars aux
  g.assign result
  setGoals rest

theorem solverChecks : True ∧ True := by
  constructor
  check_pair
  exact True.intro
