import Mathlib.Tactic.Basic
import Mathlib.Tactic.Conv
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.SimpRw
import Mathlib.Algebra.Order.Ring.Int

namespace BridgeExercise

def opened (n : Nat) := n

theorem head_ext1 (f g : Nat → Nat) (h : ∀ n, f n = g n) : f = g := by
  ext1 n
  exact h n

theorem head_congr (x y : Nat) (h : x = y) : Nat.succ x = Nat.succ y := by
  congr 1

theorem head_convert (x y : Nat) (h : x = y) (f : Nat → Prop) (hx : f x) : f y := by
  convert hx using 1
  exact h.symm

theorem head_simp_rw (p : Nat → Prop) (h : ∀ n, p n) : ∀ n, p (0 + n) := by
  simp_rw [Nat.zero_add]
  exact h

theorem head_conv_rhs (n : Nat) : n = 0 + n := by
  conv_rhs => rw [Nat.zero_add]

theorem head_dsimp (n : Nat) : (fun x => x) n = n := by
  dsimp

theorem head_rfl (n : Nat) : n = n := by
  rfl

theorem head_symm (x y : Nat) (h : x = y) : y = x := by
  symm
  exact h

theorem head_norm_cast (n m : Nat) (h : n ≤ m) : (n : Int) ≤ (m : Int) := by
  norm_cast

theorem head_beta_reduce (f : Nat → Nat) (x y : Nat) (h : f x = y) :
    (fun z => f z) x = y := by
  beta_reduce
  exact h

theorem head_generalize (f : Nat → Nat) (n : Nat) : f n = f n := by
  generalize f n = z
  rfl

theorem head_erw (n : Nat) : opened (0 + n) = n := by
  erw [Nat.zero_add]
  rfl

theorem head_ac_rfl (a b c : Nat) : a + b + c = b + (c + a) := by
  ac_rfl

theorem head_delta (n : Nat) : opened n = n := by
  delta opened
  rfl

theorem head_nth_rewrite (n m : Nat) (h : n = m) : n + n = m + n := by
  nth_rewrite 1 [h]
  rfl

theorem head_rewrite (n : Nat) : 0 + n = n := by
  rewrite [Nat.zero_add]
  rfl

theorem head_nth_rw (n m : Nat) (h : n = m) : n + n = n + m := by
  nth_rw 2 [h]

theorem head_injection (n m : Nat) (h : Nat.succ n = Nat.succ m) : n = m := by
  injection h

end BridgeExercise
