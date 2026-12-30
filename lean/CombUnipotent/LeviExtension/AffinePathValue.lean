import CombUnipotent.LeviExtension.AffinePathEntry
import CombUnipotent.LeviExtension.AffinePathScalar
import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.EffectiveEntry

/-! # The affine entry formula evaluates under the centred path -/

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

/-- The affine entry formula evaluates under the centred path. -/
theorem affine_path_value (hp : ∀ f : MvPolynomial ι ℂ, p (a f) = q f) (l : Dual ℂ X) :
    j (p ((a.comp (centeredChartShift b (u, 0))) (matrixChartPolynomial b (matrixChartEntry U (some l))))) =
      j (q (matrixChartPolynomial b (matrixChartEntry U (some l)))) +
        read l ((1 : Ω) ⊗ₜ[ℂ] (u : X)) := by
  have hscalar : algebraMap ℂ Ω (l (u : X)) =
      read l ((1 : Ω) ⊗ₜ[ℂ] (u : X)) := by
    rw [read_pure, Algebra.smul_def, mul_one]
  rw [centered_chart_section_entry U b u a l, map_add, p.commutes, hp, map_add,
    j.commutes, hscalar]

end BMSZ.Theory.LeviExtension.Effective
