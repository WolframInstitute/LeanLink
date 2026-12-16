import Lean
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Polynomial.Monic

namespace BridgeExercise

theorem head_nested_guardTarget : True := by
  guard_target =ₛ True
  exact True.intro

theorem head_nested_abelBang {A : Type} [AddCommGroup A] (x y : A) :
    x + (y - x) = y := by
  abel!

open Polynomial

theorem head_nested_monicity {R : Type} [CommRing R] [Nontrivial R] (r : R) :
    (X ^ 2 + C r : R[X]).Monic := by
  monicity <;> simp

end BridgeExercise
