import CombUnipotent.LeviExtension.CenteredChartSectionEntry
import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.EffectiveEntry

/-! # Applying the section entry formula and the extension hypothesis gives the claimed value -/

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

/-- Applying the section entry formula and the extension hypothesis gives the claimed value. -/
theorem affine_path_entry (hp : ∀ f : MvPolynomial ι ℂ, p (a f) = q f) (l : Dual ℂ X) : p ((a.comp (centeredChartShift b (u, 0))) (matrixChartPolynomial b (matrixChartEntry U (some l)))) = q (matrixChartPolynomial b (matrixChartEntry U (some l))) + algebraMap ℂ S (l (u : X)) := by
  rw [centered_chart_section_entry U b u a l, map_add, hp, p.commutes]

end BMSZ.Theory.LeviExtension.Effective
