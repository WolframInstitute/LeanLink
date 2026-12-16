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
