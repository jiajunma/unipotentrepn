import CombUnipotent.LeviExtension.FibreTensorComplex
import CombUnipotent.LeviExtension.FibreTensorKernel
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # The quotient pure-tensor map base changes to the required Ω-linear map -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω A N : Type) [Field Ω] [Algebra ℂ Ω] [CommRing A] [Algebra ℂ A]
    [Algebra A Ω] [IsScalarTower ℂ A Ω]
    [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]


/-- The quotient pure-tensor map base changes to the required Ω-linear map. -/
theorem fibre_tensor_reverse (χ : A →ₐ[ℂ] ℂ)
    (hχ : ∀ a : A, algebraMap A Ω a = algebraMap ℂ Ω (χ a)) :
    let J : Submodule A N := RingHom.ker χ.toRingHom • (⊤ : Submodule A N);
    ∃ g : (Ω ⊗[ℂ] (N ⧸ J)) →ₗ[Ω] (Ω ⊗[A] N),
      ∀ (z : Ω) (n : N), g (z ⊗ₜ[ℂ] J.mkQ n) = z ⊗ₜ[A] n := by
  classical
  let J : Submodule A N :=
    RingHom.ker χ.toRingHom • (⊤ : Submodule A N)
  change ∃ g : (Ω ⊗[ℂ] (N ⧸ J)) →ₗ[Ω] (Ω ⊗[A] N),
    ∀ (z : Ω) (n : N), g (z ⊗ₜ[ℂ] J.mkQ n) = z ⊗ₜ[A] n
  obtain ⟨f, hf⟩ := fibre_tensor_complex Ω A N
  have hker : J.restrictScalars ℂ ≤ LinearMap.ker f :=
    fibre_tensor_kernel Ω A N χ hχ f hf
  let L : (N ⧸ J) →ₗ[ℂ] (Ω ⊗[A] N) :=
    (J.restrictScalars ℂ).liftQ f hker
  refine ⟨LinearMap.liftBaseChange Ω L, ?_⟩
  intro z n
  rw [LinearMap.liftBaseChange_tmul]
  have hL : L (J.mkQ n) = f n := by
    exact Submodule.liftQ_apply (J.restrictScalars ℂ) f (h := hker) n
  rw [hL, hf n]
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end BMSZ.Theory.LeviExtension.Effective
