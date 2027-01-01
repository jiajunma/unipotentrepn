import CombUnipotent.Unitary.UFActionPeak
import CombUnipotent.Unitary.UFMatrixPow
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Every power of the real peak has a finite unitary coefficient. -/
theorem unitaryPeak_powers [Fintype I] [DecidableEq I] [Nonempty I] (D : K →* (V ≃ₗᵢ[ℂ] V)) (b : OrthonormalBasis I ℂ V) (hc : ∀ i, Continuous (fun k : K => D k (b i))) (m : ℕ) : finiteUnitaryCoefficient (fun k : K => ((unitaryPeak D b k ^ m : ℝ) : ℂ)) := by
  simpa only [Complex.ofReal_pow] using
    finite_coefficient_pow (fun k : K => (unitaryPeak D b k : ℂ))
      (unitaryPeak_coefficient D b hc) m

end BMSZ.Theory.Paper.JAMS
