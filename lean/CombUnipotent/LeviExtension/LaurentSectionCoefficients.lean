import CombUnipotent.LeviExtension.LaurentSectionWrite
import CombUnipotent.LeviExtension.LaurentSectionApply

/-! # Every output coefficient equals the corresponding input value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)}

/-- Every output coefficient equals the corresponding input value. -/
theorem laurent_section_coefficients (e : W ≃ₗ[ℂ] (ℤ →₀ U)) (F : Submodule A (G → U)) (x : ℤ →₀ ↥F) (g : G) (j : ℤ) :
    e (laurentSectionWrite e F x g) j = (x j).val g := by
  induction x using Finsupp.induction_linear with
  | zero =>
      simp
  | add a b ha hb =>
      simp [map_add, ha, hb]
  | single i f =>
      rw [laurent_section_apply, e.apply_symm_apply]
      by_cases h : j = i
      · subst j
        simp
      · have h' : i ≠ j := Ne.symm h
        simp [h, h']

end BMSZ.Theory.LeviExtension.Effective
