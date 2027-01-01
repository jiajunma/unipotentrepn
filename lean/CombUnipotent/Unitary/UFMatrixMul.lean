import CombUnipotent.Unitary.UFMatrixTensorAction
import CombUnipotent.Unitary.UFMatrixTensorTest
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- Products of finite coefficients are finite coefficients. -/
theorem finite_coefficient_mul (f : K → ℂ) (hf : finiteUnitaryCoefficient f) (g : K → ℂ) (hg : finiteUnitaryCoefficient g) : finiteUnitaryCoefficient (fun k => f k * g k) := by
  obtain ⟨I, fi, di, T, a, v, hT, ht⟩ := hf
  letI := fi
  letI := di
  obtain ⟨J, fj, dj, S, b, w, hS, hs⟩ := hg
  letI := fj
  letI := dj
  refine ⟨I × J, inferInstance, inferInstance, fun k => T k ⊗ₖ S k,
    fun p => a p.1 * b p.2, fun p => v p.1 * w p.2, ?_, ?_⟩
  · exact matrix_action_tensor T hT S hS
  · intro k
    rw [matrix_test_tensor, ht k, hs k]

end BMSZ.Theory.Paper.JAMS
