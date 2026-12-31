import CombUnipotent.LeviExtension.GeometricMotionAgreement
import CombUnipotent.LeviExtension.PencilEvaluationBase
import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.EffectiveAmbient

/-! # The point pencil identity follows from geometric agreement and base pencil evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G H U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {C : Subalgebra ℂ (H → ℂ)}
    (T : G → U →ₗ[ℂ] U) (S : H → W →ₗ[ℂ] W) (j : W →ₗ[ℂ] U) (a : U) (v : W)

/-- The point pencil identity follows from geometric agreement and base pencil evaluation. -/
theorem operator_pencil_point (h : H) (ξ : C →ₐ[ℂ] ℂ) (hξ : ∀ f : C, ξ f = f.val h) (hv : (fun k : H ↦ S k v) ∈ regular C W) (z : ℂ) : z • ((1 : ℂ) ⊗ₜ[ℂ] a) + j.lTensor ℂ (regularOperator (regularPointMap ξ W) S ((1 : ℂ) ⊗ₜ[ℂ] v)) = (1 : ℂ) ⊗ₜ[ℂ] (z • a + j (S h v)) := by
  rw [geometric_motion_agreement S h ξ hξ v hv]
  exact pencil_evaluation_base j a (S h v) z

end BMSZ.Theory.LeviExtension.CompactBase
