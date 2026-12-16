import Mathlib.Tactic.Module
import Mathlib.Tactic.Algebraize
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace BridgeExercise

theorem head_module {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : M) (r s : R) : r • (x + y) + s • x = (r + s) • x + r • y := by
  module

theorem head_match_scalars {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (x : M) (r s : R) : r • x + s • x = (s + r) • x := by
  match_scalars
  exact add_comm r s

theorem head_algebraize {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : A) :
    ∃ g : A →+* B, g a = f a := by
  algebraize [f]
  exact ⟨algebraMap A B, rfl⟩

theorem head_ring_nf {R : Type} [CommRing R] (x : R) :
    x * (1 + x) - x = x ^ 2 := by
  ring_nf

theorem head_ring1 {R : Type} [CommRing R] (x y : R) :
    (x + y) * (x - y) = x ^ 2 - y ^ 2 := by
  ring1

theorem head_abel_nf {A : Type} [AddCommGroup A] (x y : A) : (x - y) + y = x := by
  abel_nf

end BridgeExercise
