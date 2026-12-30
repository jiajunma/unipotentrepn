import CombUnipotent.LeviExtension.RegularPointScalar
import CombUnipotent.LeviExtension.RegularOmegaPoint

/-! # The regular Ω-valued point map is compatible with multiplication by a -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [Module Ω Z]
    [IsScalarTower ℂ Ω Z]

/-- The regular Ω-valued point map is compatible with multiplication by a. -/
theorem regular_omega_scalar (χ : A →ₐ[ℂ] Ω) (a : A) {f : G → Z}
    (hf : f ∈ regular A Z) :
    regularOmegaPoint χ Z (a • f) = χ a • regularOmegaPoint χ Z f := by
  change ((LinearMap.id : Z →ₗ[ℂ] Z).liftBaseChange Ω)
      (regularPointMap χ Z (a • f)) =
    χ a • ((LinearMap.id : Z →ₗ[ℂ] Z).liftBaseChange Ω)
      (regularPointMap χ Z f)
  rw [regular_point_scalar χ a hf]
  simp

end BMSZ.Theory.LeviExtension.CompactBase
