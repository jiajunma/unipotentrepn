import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.RegularPointTensor

/-! # Tensor induction proves compatibility with left scalar multiplication -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G U W B : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [CommRing B] [Algebra ℂ B] {A : Subalgebra ℂ (G → ℂ)}
    (i : A →ₐ[ℂ] B) (T : G → U →ₗ[ℂ] W)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] (w : B →ₐ[ℂ] Ω)

/-- Tensor induction proves compatibility with left scalar multiplication. -/
theorem geometric_motion_action (b : B) (Y : B ⊗[ℂ] W) : w.toLinearMap.rTensor W (b • Y) = w b • w.toLinearMap.rTensor W Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      simp [TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, map_mul]
  | add Y₁ Y₂ h₁ h₂ =>
      rw [smul_add, map_add, h₁, h₂, map_add, smul_add]

end BMSZ.Theory.LeviExtension.CompactBase
