import CombUnipotent.Orbit.Eigenflag.Variation
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Substitution followed by pointwise entry evaluation proves the formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ ι : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (b : V ≃ₗ[ℂ] (ι → ℂ)) (F : E → V)
variable (z : ι → MvPowerSeries σ ℂ)

/-- Substitution followed by pointwise entry evaluation proves the formula. -/
theorem cayley_path_polynomial (hz : ∀ i, rational_value e MvPowerSeries.X (fun y ↦ b (F y) i) (z i)) (l : Dual ℂ V) :
    rational_value e MvPowerSeries.X (fun y ↦ l (F y)) (MvPolynomial.aeval z (matrixChartPolynomial b l)) := by
  have hsub := rational_value.substitute (F := fun y ↦ b (F y)) hz (matrixChartPolynomial b l)
  exact hsub.congr (near_zero.all (fun y ↦ matrix_chart_entry_eval b l (F y)))

end BMSZ.Theory.LeviExtension.Effective
