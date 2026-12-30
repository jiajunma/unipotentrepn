import CombUnipotent.LeviExtension.RegularPointPure

/-! # A constant vector specializes to the canonical scalar extension of the vector -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- A constant vector specializes to the canonical scalar extension of the vector. -/
theorem regular_point_apply (χ : A →ₐ[ℂ] Ω) (u : U) :
    regularPointMap χ U (fun _ ↦ u) = (1 : Ω) ⊗ₜ[ℂ] u := by
  have h := regular_point_pure χ (1 : A) u
  have hf : (fun g ↦ (1 : A).val g • u) = (fun _ ↦ u) := by
    funext g
    change (1 : ℂ) • u = u
    exact one_smul ℂ u
  rw [hf] at h
  simpa using h

end BMSZ.Theory.LeviExtension.CompactBase
