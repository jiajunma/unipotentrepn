import CombUnipotent.LeviExtension.GeometricMotionEntry
import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.RegularPointTensor

/-! # Pure-tensor representatives extend linearly to all tensors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G U W B : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [CommRing B] [Algebra ℂ B] {A : Subalgebra ℂ (G → ℂ)}
    (i : A →ₐ[ℂ] B) (T : G → U →ₗ[ℂ] W)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] (w : B →ₐ[ℂ] Ω)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Pure-tensor representatives extend linearly to all tensors. -/
theorem geometric_motion_representation (X : B ⊗[ℂ] U) :
    ∃ Y : B ⊗[ℂ] W, ∀ {K : Type} [Field K] [Algebra ℂ K] (z : B →ₐ[ℂ] K),
      z.toLinearMap.rTensor W Y =
        regularOperator (regularPointMap (z.comp i) W) T (z.toLinearMap.rTensor U X) := by
  induction X using TensorProduct.induction_on with
  | zero =>
      refine ⟨0, ?_⟩
      intro K _ _ z
      simp
  | tmul b u =>
      refine ⟨b • i.toLinearMap.rTensor W ((tensorFunctions A W).leftInverse (fun g ↦ T g u)), ?_⟩
      intro K _ _ z
      exact geometric_motion_entry (i := i) (T := T) (w := z) b u
  | add X₁ X₂ ih₁ ih₂ =>
      obtain ⟨Y₁, h₁⟩ := ih₁
      obtain ⟨Y₂, h₂⟩ := ih₂
      refine ⟨Y₁ + Y₂, ?_⟩
      intro K _ _ z
      simp only [map_add]
      rw [h₁ z, h₂ z]

end BMSZ.Theory.LeviExtension.CompactBase
