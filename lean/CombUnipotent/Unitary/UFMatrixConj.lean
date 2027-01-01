import CombUnipotent.Unitary.UFMatrixConjAction
import CombUnipotent.Unitary.UFMatrixConjTest
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- Complex conjugation preserves finite coefficients. -/
theorem finite_coefficient_conj (f : K → ℂ) (hf : finiteUnitaryCoefficient f) : finiteUnitaryCoefficient (fun k => conj (f k)) := by
  classical
  obtain ⟨I, fi, di, T, a, v, hT, ht⟩ := hf
  letI : Fintype I := fi
  letI : DecidableEq I := di
  refine ⟨I, fi, di, (fun k => (T k).map (conj : ℂ →+* ℂ)),
    (fun i => conj (a i)), (fun i => conj (v i)), ?_, ?_⟩
  · exact matrix_action_conj T hT
  · intro k
    rw [matrix_test_conj, ht k]

end BMSZ.Theory.Paper.JAMS
