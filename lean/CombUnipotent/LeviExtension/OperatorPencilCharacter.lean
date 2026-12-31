import CombUnipotent.LeviExtension.GeometricMotionAgreement
import CombUnipotent.LeviExtension.OperatorPencilPoint
import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.EffectiveAmbient

/-! # Evaluate the inner and outer operator pencils at their characters -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G H U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {C : Subalgebra ℂ (H → ℂ)}
    (T : G → U →ₗ[ℂ] U) (S : H → W →ₗ[ℂ] W) (j : W →ₗ[ℂ] U) (a : U) (v : W)

/-- Evaluate the inner and outer operator pencils at their characters. -/
theorem operator_pencil_character (g : G) (h : H) (χ : A →ₐ[ℂ] ℂ) (ξ : C →ₐ[ℂ] ℂ)
    (hχ : ∀ f : A, χ f = f.val g) (hξ : ∀ f : C, ξ f = f.val h)
    (hT : ∀ u : U, (fun k : G ↦ T k u) ∈ regular A U)
    (hv : (fun k : H ↦ S k v) ∈ regular C W) (z : ℂ) :
    regularOperator (regularPointMap χ U) T
        (z • ((1 : ℂ) ⊗ₜ[ℂ] a) +
          j.lTensor ℂ (regularOperator (regularPointMap ξ W) S ((1 : ℂ) ⊗ₜ[ℂ] v))) =
      ((1 : ℂ) ⊗ₜ[ℂ] T g (z • a + j (S h v))) := by
  have hinner :
      regularOperator (regularPointMap ξ W) S ((1 : ℂ) ⊗ₜ[ℂ] v) =
        (1 : ℂ) ⊗ₜ[ℂ] S h v :=
    geometric_motion_agreement S h ξ hξ v hv
  rw [hinner, pencil_evaluation_base j a (S h v) z]
  exact geometric_motion_agreement T g χ hχ (z • a + j (S h v))
    (hT (z • a + j (S h v)))

end BMSZ.Theory.LeviExtension.CompactBase
