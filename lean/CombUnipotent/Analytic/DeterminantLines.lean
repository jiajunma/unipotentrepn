import CombUnipotent.Analytic.DeterminantCharacter

/-! # Global exponential lines and their germs in the determinant-one group -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

theorem special_exp_line_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    (∀ t : ℂ, (NormedSpace.exp (t • X)).det = 1) ↔ X.trace = 0 := by
  constructor
  · intro h
    exact matrix_local_exp_trace (Filter.Eventually.of_forall h)
  · intro h t
    rw [matrix_det_exp, Matrix.trace_smul, h]
    simp

theorem special_exp_local_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    (∀ᶠ t : ℂ in 𝓝 0, (NormedSpace.exp (t • X)).det = 1) ↔ X.trace = 0 := by
  constructor
  · intro h
    exact matrix_local_exp_trace h
  · intro h
    refine Filter.Eventually.of_forall fun t => ?_
    rw [matrix_det_exp, Matrix.trace_smul, h, smul_zero, Complex.exp_zero]

end BMSZ.Counting.Analytic
