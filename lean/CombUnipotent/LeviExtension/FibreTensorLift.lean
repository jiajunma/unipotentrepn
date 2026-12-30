import CombUnipotent.LeviExtension.FibreTensorBalanced
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # Lift the single-vector quotient map to the relative tensor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω A N : Type) [Field Ω] [Algebra ℂ Ω] [CommRing A] [Algebra ℂ A]
    [Algebra A Ω] [IsScalarTower ℂ A Ω]
    [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]


/-- Lift the single-vector quotient map to the relative tensor. -/
theorem fibre_tensor_lift (χ : A →ₐ[ℂ] ℂ)
    (hχ : ∀ a : A, algebraMap A Ω a = algebraMap ℂ Ω (χ a)) :
    ∃ f : (Ω ⊗[A] N) →ₗ[Ω]
        (Ω ⊗[ℂ] (N ⧸ (RingHom.ker χ.toRingHom • (⊤ : Submodule A N)))),
      ∀ (z : Ω) (n : N),
        f (z ⊗ₜ[A] n) =
          z ⊗ₜ[ℂ] (RingHom.ker χ.toRingHom • (⊤ : Submodule A N)).mkQ n := by
  obtain ⟨g, hg⟩ := fibre_tensor_balanced Ω A N χ hχ
  refine ⟨LinearMap.liftBaseChange Ω g, ?_⟩
  intro z n
  rw [LinearMap.liftBaseChange_tmul, hg n, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end BMSZ.Theory.LeviExtension.Effective
