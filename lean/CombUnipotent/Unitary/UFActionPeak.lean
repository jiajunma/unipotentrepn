import CombUnipotent.Unitary.UFActionTrace
import CombUnipotent.Unitary.UFActionNormalize
import CombUnipotent.Unitary.UFPeakFormula
import CombUnipotent.Unitary.UFMatrixConj
import CombUnipotent.Unitary.UFMatrixScalar
import CombUnipotent.Unitary.UFMatrixConst
import CombUnipotent.Unitary.UFMatrixAdd
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The embedded real peak is one coefficient of a finite unitary action. -/
theorem unitaryPeak_coefficient [Fintype I] [DecidableEq I] [Nonempty I] (D : K →* (V ≃ₗᵢ[ℂ] V)) (b : OrthonormalBasis I ℂ V) (hc : ∀ i, Continuous (fun k : K => D k (b i))) : finiteUnitaryCoefficient (fun k : K => (unitaryPeak D b k : ℂ)) := by
  have ht := orbit_trace_coefficient D b hc
  have htc := finite_coefficient_conj _ ht
  have hadd := finite_coefficient_add _ ht _ htc
  have hscale := finite_coefficient_scale _ hadd
    ((2 * (Fintype.card I : ℂ))⁻¹ * (1 / 2))
  have hconst := finite_coefficient_const (K := K) (1 / 2 : ℂ)
  have hsum := finite_coefficient_add _ hconst _ hscale
  have hfun :
      (fun k : K => (unitaryPeak D b k : ℂ)) =
        fun k : K =>
          (1 / 2 : ℂ) +
            ((2 * (Fintype.card I : ℂ))⁻¹ * (1 / 2)) *
              (LinearMap.trace ℂ V (D k).toLinearEquiv.toLinearMap +
                conj (LinearMap.trace ℂ V (D k).toLinearEquiv.toLinearMap)) := by
    funext k
    rw [unitaryPeak_trace D b k]
    exact peak_conjugate_normalization
      (LinearMap.trace ℂ V (D k).toLinearEquiv.toLinearMap) (Fintype.card I)
  rw [hfun]
  exact hsum

end BMSZ.Theory.Paper.JAMS
