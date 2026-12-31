import CombUnipotent.Orbit.Eigenflag.Variation
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Evaluate the Cayley tensor by expanding its defining sum -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ ι : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (b : V ≃ₗ[ℂ] (ι → ℂ)) (F : E → V)
variable (z : ι → MvPowerSeries σ ℂ)

/-- Evaluate the Cayley tensor by expanding its defining sum. -/
theorem cayley_path_read (l : Dual ℂ V) :
    read l (∑ i, (z i) ⊗ₜ[ℂ] (b.symm (Pi.basisFun ℂ ι i))) =
      MvPolynomial.aeval z (matrixChartPolynomial b l) := by
  rw [map_sum]
  simp_rw [read_pure]
  change _ = MvPolynomial.aeval z
    (∑ i, MvPolynomial.C (l (b.symm (Pi.basisFun ℂ ι i))) * MvPolynomial.X i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  exact Algebra.smul_def _ _

end BMSZ.Theory.LeviExtension.Effective
