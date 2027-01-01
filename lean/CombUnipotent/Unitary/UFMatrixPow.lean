import CombUnipotent.Unitary.UFMatrixConst
import CombUnipotent.Unitary.UFMatrixMul
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- Every natural power of a finite coefficient is a finite coefficient. -/
theorem finite_coefficient_pow (f : K → ℂ) (hf : finiteUnitaryCoefficient f) (m : ℕ) : finiteUnitaryCoefficient (fun k => f k ^ m) := by
  induction m with
  | zero =>
      simpa only [pow_zero] using (finite_coefficient_const (K := K) (1 : ℂ))
  | succ m ih =>
      simpa only [pow_succ] using
        (finite_coefficient_mul (fun k => f k ^ m) ih f hf)

end BMSZ.Theory.Paper.JAMS
