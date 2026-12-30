import CombUnipotent.LeviExtension.LaurentSectionWrite

/-! # Single inputs reduce to one Laurent coefficient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)}

/-- Single inputs reduce to one Laurent coefficient. -/
theorem laurent_section_apply (e : W ≃ₗ[ℂ] (ℤ →₀ U)) (F : Submodule A (G → U)) (i : ℤ) (f : F) (g : G) :
    laurentSectionWrite e F (Finsupp.single i f) g = e.symm (Finsupp.single i (f.val g)) := by
  unfold laurentSectionWrite
  rw [Finsupp.lsum_single] <;> rfl

end BMSZ.Theory.LeviExtension.Effective
