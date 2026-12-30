import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # The quotient algebra map is the composite of δ with quotienting -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {X ι B : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (u : ↥U)
    [CommRing B] [Algebra ℂ B] (a : MvPolynomial ι ℂ →ₐ[ℂ] B)

/-- The quotient algebra map is the composite of δ with quotienting. -/
theorem centered_chart_quotient (I : Ideal B) :
    letI := ((Ideal.Quotient.mk I).comp ((a.comp (centeredChartShift b (u, 0))).toRingHom)).toAlgebra
    ∀ q : MvPolynomial ι ℂ, algebraMap (MvPolynomial ι ℂ) (B ⧸ I) q = Ideal.Quotient.mk I ((a.comp (centeredChartShift b (u, 0))) q) := by
  letI := ((Ideal.Quotient.mk I).comp ((a.comp (centeredChartShift b (u, 0))).toRingHom)).toAlgebra
  intro q
  rfl

end BMSZ.Theory.LeviExtension.Effective
