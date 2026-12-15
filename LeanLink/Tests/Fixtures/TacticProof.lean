theorem swapProof (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  obtain ⟨hp, hq⟩ := h
  constructor
  · exact hq
  · exact hp

theorem inductionInline (n : Nat) : 0 + n = n := by
  induction n with
  | succ k ih => exact congrArg Nat.succ ih
  | zero => rfl

theorem simpLocal (n : Nat) (h : 0 + n = 1) : n = 1 := by
  let saved := n
  simp only [Nat.zero_add] at h
  exact h

theorem simpDischarge (n : Nat) (h : n = 0) : (if n = 0 then 7 else 9) = 7 := by
  simp (disch := assumption) only [if_pos]

theorem haveProof (n : Nat) : (0 + n) + 0 = n := by
  have hn : 0 + n = n := by
    rw [Nat.zero_add]
  rw [Nat.add_zero, hn]

theorem easyOmega (n : Nat) (h : n ≤ 3) : n < 5 := by omega

theorem splitCases (p q : Prop) (h : p ∨ q) : q ∨ p := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq

theorem byCasesProof (p : Prop) : p ∨ ¬p := by
  by_cases hp : p
  · left; exact hp
  · right; exact hp

theorem calcProof (a b c : Nat) (hab : a = b) (hbc : b = c) : a = c := by
  calc
    a = b := by exact hab
    _ = c := by assumption

theorem convProof (a b : Nat) (h : a = b) : a + 1 = b + 1 := by
  conv => lhs; arg 1; rw [h]

theorem chooseProof (a : Nat) : ∃ n : Nat, n = a ∧ a = n := by
  refine ⟨a, ?_, ?_⟩ <;> rfl

theorem deferredProof (n : Nat) : n = n ∧ True := by
  constructor
  rotate_left
  · trivial
  · rfl

theorem laterGoal (a : Nat) : ∃ n : Nat, n = a := by
  apply Exists.intro
  · rfl

macro "myClosure" : tactic => `(tactic| first | assumption | rfl)

theorem plugin (p : Prop) (h : p) : p := by myClosure

theorem lambdaExample : ∀ p : Prop, p → p := fun p => by
  intro hp
  assumption

theorem param.{u} {α : Type u} (a : α) : a = a := by rfl

theorem computedProof : 1 + 1 = 2 := by decide

theorem inductionZeroFirst (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem witnessFirst (a : Nat) : ∃ n : Nat, n = a := by
  refine ⟨?_, ?_⟩
  · exact a
  · rfl

theorem usesEarlier (n : Nat) : n = 0 + n := by
  exact (inductionInline n).symm

theorem twoTactics (p q : Prop) (h : p) (h₂ : q) : p ∧ q :=
  ⟨by assumption, by exact h₂⟩

theorem splitEquation : ∀ n : Nat, n = n
  | 0 => by rfl
  | 1 => by rfl
  | _ + 2 => by exact Eq.refl _

theorem recursiveProof : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | k + 1 => by
    exact congrArg Nat.succ (recursiveProof k)

section
variable {α : Type} (x : α)

def holdValue (a : α) : Nat → α
  | 0 => a
  | n+1 => holdValue a n

theorem recursiveSimp (a : α) : ∀ n : Nat, holdValue a n = a
  | 0 => by rfl
  | k+1 => by simp only [holdValue, recursiveSimp]

theorem recursiveSection : ∀ n : Nat, holdValue x n = x
  | 0 => by rfl
  | k+1 => by rw [holdValue, recursiveSection k]

end

theorem plainTerm (p : Prop) (h : p) : p := h

theorem admitted : False := by sorry

theorem hiddenAdmission : True := by
  exact False.elim admitted
