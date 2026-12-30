import CombUnipotent.LeviExtension.RegularPointPure
import CombUnipotent.LeviExtension.RegularOmegaPoint

/-! # The regular Ω-point evaluates a pure scalar function -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [Module Ω Z]
    [IsScalarTower ℂ Ω Z]

/-- The regular Ω-point evaluates a pure scalar function. -/
theorem regular_omega_pure (χ : A →ₐ[ℂ] Ω) (a : A) (z : Z) :
    regularOmegaPoint χ Z (fun g ↦ a.val g • z) = χ a • z := by
  change (((LinearMap.id : Z →ₗ[ℂ] Z).liftBaseChange Ω).restrictScalars ℂ)
      (regularPointMap χ Z (fun g ↦ a.val g • z)) = χ a • z
  rw [regular_point_pure]
  simp

end BMSZ.Theory.LeviExtension.CompactBase
