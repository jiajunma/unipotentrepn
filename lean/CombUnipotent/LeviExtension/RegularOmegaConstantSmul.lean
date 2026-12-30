import CombUnipotent.LeviExtension.RegularOmegaPost
import CombUnipotent.LeviExtension.RegularOmegaPoint

/-! # Constant scalar multiplication commutes with the regular Ω-point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [Module Ω Z]
    [IsScalarTower ℂ Ω Z]

/-- Constant scalar multiplication commutes with the regular Ω-point. -/
theorem regular_omega_constant_smul (χ : A →ₐ[ℂ] Ω) (z : Ω) {f : G → Z}
    (hf : f ∈ Effective.regular A Z) :
    regularOmegaPoint χ Z (fun g ↦ z • f g) = z • regularOmegaPoint χ Z f := by
  let Lz : Z →ₗ[Ω] Z := z • LinearMap.id
  have h := regular_omega_post (W := Z) χ Lz hf
  simpa [Lz] using h

end BMSZ.Theory.LeviExtension.CompactBase
