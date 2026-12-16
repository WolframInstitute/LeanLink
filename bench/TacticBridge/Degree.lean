import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Polynomial.Monic

namespace BridgeExercise

open Polynomial

theorem head_compute_degree {R : Type} [CommRing R] (r : R) :
    (X ^ 2 + C r : R[X]).natDegree ≤ 2 := by
  compute_degree

theorem head_compute_degree! {R : Type} [CommRing R] [Nontrivial R] (r : R) :
    (X ^ 3 + C r : R[X]).natDegree = 3 := by
  compute_degree!

theorem head_monicity! {R : Type} [CommRing R] [Nontrivial R] (r : R) :
    (X ^ 2 + X + C r : R[X]).Monic := by
  monicity!

end BridgeExercise
