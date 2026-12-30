import CombUnipotent.LeviExtension.CenteredChartSectionTime
import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.EffectiveEntry

/-! # Evaluate the centred path on the time polynomial using extension through p -/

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

/-- Evaluate the centred path on the time polynomial using extension through p. -/
theorem affine_path_time (hp : ∀ f : MvPolynomial ι ℂ, p (a f) = q f) : p ((a.comp (centeredChartShift b (u, 0))) (matrixChartPolynomial b (matrixChartEntry U none))) = q (matrixChartPolynomial b (matrixChartEntry U none)) := by
  rw [centered_chart_section_time U b u a]
  exact hp _

end BMSZ.Theory.LeviExtension.Effective
