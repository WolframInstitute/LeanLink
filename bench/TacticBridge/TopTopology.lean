import Mathlib.Topology.Continuous
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FunProp

namespace BridgeExercise

open Filter

theorem head_filter_upwards {α : Type} (l : Filter α) (p q : α → Prop)
    (hp : ∀ᶠ x in l, p x) (hq : ∀ᶠ x in l, q x) : ∀ᶠ x in l, p x ∧ q x := by
  filter_upwards [hp, hq] with x hx hy
  exact ⟨hx, hy⟩

theorem head_fun_prop {X : Type} [TopologicalSpace X] (f : X → X) (h : Continuous f) :
    Continuous (fun x => f (f x)) := by
  fun_prop

end BridgeExercise
