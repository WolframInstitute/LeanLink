import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Nontriviality

namespace BridgeExercise

open CategoryTheory Filter MeasureTheory

theorem head_cat_disch {C : Type} [Category C] {X Y : C} (f : X ⟶ Y) : 𝟙 X ≫ f = f := by
  cat_disch

theorem head_aesop_cat {C : Type} [Category C] {X Y : C} (f : X ⟶ Y) : f ≫ 𝟙 Y = f := by
  aesop_cat

theorem head_isBoundedDefault {X : Type} [Preorder X] [OrderTop X] (F : Filter X) :
    F.IsBounded (· ≤ ·) := by
  isBoundedDefault

theorem head_cfc_tac {p : Prop} (hp : p) : p := by
  cfc_tac

theorem head_volume_tac {X : Type} [MeasureSpace X] : Nonempty (Measure X) :=
  ⟨by volume_tac⟩

theorem head_toFinite_tac {X : Type} [Finite X] (s : Set X) : s.Finite := by
  toFinite_tac

theorem head_nontriviality {X : Type} (x y : X) (h : x = y) : y = x := by
  nontriviality X
  exact h.symm

end BridgeExercise
