import CombUnipotent.LeviExtension.GeometricMotionRepresentation
import CombUnipotent.LeviExtension.PencilEvaluationFormula

/-! # Represent the entire geometric pencil by one tensor over a common coefficient algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G H U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {C : Subalgebra ℂ (H → ℂ)}
    (T : G → U →ₗ[ℂ] U) (S : H → W →ₗ[ℂ] W) (j : W →ₗ[ℂ] U) (a : U) (v : W)
    {B : Type} [CommRing B] [Algebra ℂ B]
    (i : A →ₐ[ℂ] B) (p : C →ₐ[ℂ] B) (t : B)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Represent the entire geometric pencil by one tensor over a common coefficient algebra. -/
theorem operator_pencil_representation :
    ∃ D : B ⊗[ℂ] U, ∀ {K : Type} [Field K] [Algebra ℂ K] (z : B →ₐ[ℂ] K),
      z.toLinearMap.rTensor U D =
      regularOperator (regularPointMap (z.comp i) U) T
        (z t • ((1 : K) ⊗ₜ[ℂ] a) +
          j.lTensor K (regularOperator (regularPointMap (z.comp p) W) S ((1 : K) ⊗ₜ[ℂ] v))) := by
  obtain ⟨Y, hY⟩ := geometric_motion_representation p S ((1 : B) ⊗ₜ[ℂ] v)
  obtain ⟨D, hD⟩ := geometric_motion_representation i T (t ⊗ₜ[ℂ] a + j.lTensor B Y)
  refine ⟨D, ?_⟩
  intro K _ _ z
  rw [hD z, pencil_evaluation_formula j a Y t z, hY z]
  have hz : z.toLinearMap 1 = 1 := map_one z
  rw [LinearMap.rTensor_tmul, hz]

end BMSZ.Theory.LeviExtension.CompactBase
