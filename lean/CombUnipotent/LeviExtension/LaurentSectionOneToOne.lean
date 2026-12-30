import CombUnipotent.LeviExtension.LaurentSectionWrite
import CombUnipotent.LeviExtension.LaurentSectionCoefficients

/-! # Equality of the written functions implies equality of Laurent inputs -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)}

/-- Equality of the written functions implies equality of Laurent inputs. -/
theorem laurent_section_one_to_one (e : W ≃ₗ[ℂ] (ℤ →₀ U)) (F : Submodule A (G → U)) : Function.Injective (laurentSectionWrite e F) := by
  intro x y h
  apply Finsupp.ext
  intro j
  apply Subtype.ext
  apply funext
  intro g
  have h' := congrArg (fun w : W => e w j) (congrFun h g)
  rw [laurent_section_coefficients e F x g j, laurent_section_coefficients e F y g j] at h'
  exact h'

end BMSZ.Theory.LeviExtension.Effective
