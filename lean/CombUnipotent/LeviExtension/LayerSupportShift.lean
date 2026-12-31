import CombUnipotent.LeviExtension.LayerSupportIdeal
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.CentralLocus
import CombUnipotent.Orbit.Eigenflag.CartanEquations
import CombUnipotent.Orbit.Eigenflag.ConeVertex

/-! # Evaluate the shifted chart at the base pair -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC LaurentPolynomial
open scoped Classical TensorProduct

theorem layer_support_shift {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {ι : Type} [Fintype ι] [DecidableEq ι] (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)) {x : MvPolynomial ι ℂ →ₐ[ℂ] ℂ} :
    ∀ u : Q.g × ℂ, x.comp (centeredChartShift b u) = MvPolynomial.aeval (b (base_pair b x + u)) := by
  intro u
  exact (congrArg (fun f : MvPolynomial ι ℂ →ₐ[ℂ] ℂ => f.comp (centeredChartShift b u)) (eval_base_pair b x)).symm.trans (centered_chart_eval b u (base_pair b x))

end BMSZ.Theory.LeviExtension.Effective
