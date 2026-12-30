import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.CenteredChartShift

/-! # Evaluate read on the pure tensor with unit scalar -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {X ι B : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (u : ↥U)
    [CommRing B] [Algebra ℂ B] (a : MvPolynomial ι ℂ →ₐ[ℂ] B)
    {S Ω : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    (q : MvPolynomial ι ℂ →ₐ[ℂ] S) (p : B →ₐ[ℂ] S) (j : S →ₐ[ℂ] Ω)

/-- Evaluate read on the pure tensor with unit scalar. -/
theorem affine_path_scalar (l : Dual ℂ X) : read l ((1 : Ω) ⊗ₜ[ℂ] (u : X)) = algebraMap ℂ Ω (l (u : X)) := by
  rw [read_pure l (1 : Ω) (u : X), Algebra.smul_def, mul_one]

end BMSZ.Theory.LeviExtension.Effective
