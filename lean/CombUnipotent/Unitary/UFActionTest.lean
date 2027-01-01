import CombUnipotent.Unitary.UFActionPowers
import CombUnipotent.Unitary.UFPeakInverse
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- One row and column give the test for every group element at the chosen power. -/
theorem unitaryPeak_inverse_test [Fintype I] [DecidableEq I] [Nonempty I] (D : K →* (V ≃ₗᵢ[ℂ] V)) (b : OrthonormalBasis I ℂ V) (hc : ∀ i, Continuous (fun k : K => D k (b i))) (m : ℕ) : ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (T : K → Matrix J J ℂ) (a v : J → ℂ), unitaryMatrixAction T ∧ ∀ k : K, matrixTest a (T k⁻¹) v = ((unitaryPeak D b k ^ m : ℝ) : ℂ) := by
  obtain ⟨J, hJ, hDec, T, a, v, hT, hEval⟩ :=
    unitaryPeak_powers D b hc m
  refine ⟨J, hJ, hDec, T, a, v, hT, ?_⟩
  intro k
  calc
    matrixTest a (T k⁻¹) v =
        ((unitaryPeak D b k⁻¹ ^ m : ℝ) : ℂ) := hEval k⁻¹
    _ = ((unitaryPeak D b k ^ m : ℝ) : ℂ) := by
      rw [unitaryPeak_inv D b k]

end BMSZ.Theory.Paper.JAMS
