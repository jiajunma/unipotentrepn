import CombUnipotent.Unitary.UFMatrixBlockAction
import CombUnipotent.Unitary.UFMatrixBlockTest
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- Sums of two coefficients are coefficients. -/
theorem finite_coefficient_add (f : K → ℂ) (hf : finiteUnitaryCoefficient f) (g : K → ℂ) (hg : finiteUnitaryCoefficient g) : finiteUnitaryCoefficient (fun k => f k + g k) := by
  obtain ⟨I, fi, di, T, a, v, hT, ht⟩ := hf
  obtain ⟨J, fj, dj, S, b, w, hS, hs⟩ := hg
  letI : Fintype I := fi
  letI : DecidableEq I := di
  letI : Fintype J := fj
  letI : DecidableEq J := dj
  refine ⟨I ⊕ J, inferInstance, inferInstance,
    fun k => Matrix.fromBlocks (T k) 0 0 (S k),
    Sum.elim a b, Sum.elim v w, ?_, ?_⟩
  · exact matrix_action_sum T hT S hS
  · intro k
    rw [matrix_test_sum, ht k, hs k]

end BMSZ.Theory.Paper.JAMS
