import Lean

namespace BridgeExercise

theorem head_exact? (p : Prop) (h : p) : p := by
  exact? using h

theorem head_apply? (p q : Prop) (f : p → q) (h : p) : q := by
  apply? using f, h

theorem head_simp? (n : Nat) : 0 + n = n := by
  simp?

theorem head_simp_all? (p q : Prop) (h : p ↔ q) (hp : p) : q := by
  simp_all?

theorem head_dsimp? (n : Nat) : (fun k : Nat => Nat.succ k) n = Nat.succ n := by
  dsimp?

theorem head_rw? (x y : Nat) (h : x = y) : Nat.succ x = Nat.succ y := by
  rw?

theorem head_grind? (p q : Prop) (f : p → q) (h : p) : q := by
  grind?

end BridgeExercise
