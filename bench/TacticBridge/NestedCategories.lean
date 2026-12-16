import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Measurability
import Mathlib.MeasureTheory.MeasurableSpace.Basic

namespace BridgeExercise
open CategoryTheory

theorem head_nested_cat (C : Type) [Category C] (X Y : C) (f : X ⟶ Y) : 𝟙 X ≫ f = f := by
  aesop_cat

theorem head_nested_disch (C : Type) [Category C] (X Y : C) (f : X ⟶ Y) : f ≫ 𝟙 Y = f := by
  cat_disch

theorem head_nested_finite (s : Set (Fin 3)) : s.Finite := by
  toFinite_tac

theorem head_nested_measurable (α : Type) [MeasurableSpace α] : Measurable (fun x : α => x) := by
  measurability

end BridgeExercise
