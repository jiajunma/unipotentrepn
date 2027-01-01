import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.LayerSupportKernel

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag BMSZ.Analysis.SectionTen.Moment
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : End ℂ V} {ys : DualPart}
    {ι α : Type} [Fintype ι] [DecidableEq ι] [Finite α]

    {a c : ι → TrivSqZeroExt ℂ ℂ}
    {p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p)}
    {w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (α → ℂ)}
    {W : α → MvPolynomial ι ℂ}
    {z : C.g} {f : MvPolynomial ι ℂ} {y : C.g × ℂ}

/-- Evaluate a translated polynomial. -/
theorem slice_eval (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (u : C.g × ℂ)
    (y : C.g × ℂ) (f : MvPolynomial ι ℂ) :
    MvPolynomial.aeval (b y) (centeredChartShift b u f) =
      MvPolynomial.aeval (b (y + u)) f := by
  simpa only [AlgHom.comp_apply] using
    DFunLike.congr_fun (centered_chart_eval b u y) f

end BMSZ.Theory.LeviExtension.Effective
