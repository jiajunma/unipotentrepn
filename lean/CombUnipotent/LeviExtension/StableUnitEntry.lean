import CombUnipotent.LeviExtension.StableFunctionEntry
import CombUnipotent.LeviExtension.StableUnitParameter

/-! # The space is stable under the unit target algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
    [Module S U] [IsScalarTower ℂ S U] {A : Subalgebra ℂ (G → ℂ)}
    (F : Submodule A (G → U))

/-- The space is stable under the unit target algebra. -/
theorem stable_unit_entry {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X)
    (h : ∀ l : Dual ℂ X, ∀ x ∈ F, (fun g ↦ read l (u g)) • x ∈ F) :
    ∀ b : target u 1 1, ∀ x ∈ F, b.val • x ∈ F := by
  refine stable_function_entry F u 1 1 h ?_ ?_
  · intro x hx
    rw [stable_unit_parameter (S := S)]
    exact hx
  · intro x hx
    rw [stable_unit_parameter (S := S)]
    exact hx

end BMSZ.Theory.LeviExtension.Effective
