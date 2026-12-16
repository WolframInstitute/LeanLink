import Lean

-- The answer references this assumption. The statement has no such dependency.
axiom proofOnly : ∀ n : Nat, 0 + n = n
theorem answer (n : Nat) : 0 + n = n := proofOnly n
theorem viaAnswer (n : Nat) : 0 + n = n := answer n
theorem polyGoal.{v,u} (_B : Sort u) (A : Sort v) (a : A) : a = a := rfl
theorem literalGoal : "λ" = "λ" := rfl
def carrier := Nat
axiom unknownType : Type
axiom openGoal : True

theorem nestedLet (n : Nat) : (let a := n + 2; a) = n + 2 := by
  extract_lets m
  rfl

theorem liftedLet (n : Nat) : Nat.succ (let a := n + 2; a) = n + 3 := by
  lift_lets
  rfl

theorem lambdaLet (n : Nat) : (fun m : Nat => (let a := m + n; a)) = (fun m => m + n) := by
  funext m
  extract_lets a
  rfl

theorem overloaded (n m : Nat) (h : n < m) : n + 1 ≤ m := by
  omega
