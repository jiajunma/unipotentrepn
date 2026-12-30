import CombUnipotent.LeviExtension.RegularPointApply
import CombUnipotent.LeviExtension.RegularOmegaPoint

/-! # The regular evaluation map fixes constant vectors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [Module Ω Z]
    [IsScalarTower ℂ Ω Z]

/-- The regular evaluation map fixes constant vectors. -/
theorem regular_omega_const (χ : A →ₐ[ℂ] Ω) (z : Z) :
    regularOmegaPoint χ Z (fun _ : G ↦ z) = z := by
  simp only [regularOmegaPoint, LinearMap.comp_apply]
  rw [regular_point_apply]
  simp

end BMSZ.Theory.LeviExtension.CompactBase
