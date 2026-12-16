import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Finiteness

namespace BridgeExercise

theorem head_borelize (X : Type) [TopologicalSpace X] : Nonempty (MeasurableSpace X) := by
  borelize X
  exact ⟨inferInstance⟩

theorem head_measurability {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (f : X → Y) (g : Y → Z) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => g (f x)) := by
  measurability

theorem head_continuity {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X → Y) (g : Y → Z) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => g (f x)) := by
  continuity

theorem head_finiteness (n : ℕ) : (n : ENNReal) < ⊤ := by
  finiteness

end BridgeExercise
