import CombUnipotent.Unitary.UFMatrixScale
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- Scalar multiples of coefficients are coefficients. -/
theorem finite_coefficient_scale (f : K → ℂ) (hf : finiteUnitaryCoefficient f) (z : ℂ) : finiteUnitaryCoefficient (fun k => z * f k) := by
  obtain ⟨I, fi, di, T, a, v, hT, ht⟩ := hf
  letI : Fintype I := fi
  letI : DecidableEq I := di
  refine ⟨I, fi, di, T, fun i => z * a i, v, hT, ?_⟩
  intro k
  rw [matrix_test_scale, ht k]

end BMSZ.Theory.Paper.JAMS
