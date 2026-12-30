import CombUnipotent.LeviExtension.RegularPost

/-! # Every fixed Laurent coefficient of a regular section is regular -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)}

/-- Every fixed Laurent coefficient of a regular section is regular. -/
theorem laurent_section_regular (e : W ≃ₗ[ℂ] (ℤ →₀ U)) (f : G → W) (hf : f ∈ regular A W) (i : ℤ) :
    (fun g ↦ e (f g) i) ∈ regular A U := by
  let L : W →ₗ[ℂ] U := (Finsupp.lapply i).comp e.toLinearMap
  have h := regular_post hf L
  convert h using 1
  funext g
  rfl

end BMSZ.Theory.LeviExtension.Effective
