import CombUnipotent.Unitary.UFMatrixConst
import CombUnipotent.Unitary.UFMatrixAdd
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- Finite sums of coefficients are coefficients. -/
theorem finite_coefficient_sum (s : Finset I) (F : I → K → ℂ) (hf : ∀ i, finiteUnitaryCoefficient (F i)) : finiteUnitaryCoefficient (fun k => ∑ i ∈ s, F i k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : finiteUnitaryCoefficient (fun _ : K => (0 : ℂ)) :=
        finite_coefficient_const 0
      simpa only [Finset.sum_empty] using h0
  | insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using
        finite_coefficient_add (F i) (hf i) (fun k => ∑ j ∈ s, F j k) ih

end BMSZ.Theory.Paper.JAMS
