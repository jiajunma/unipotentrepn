import CombUnipotent.Theory.GoodIntegralOscillatorTubeRows

/-! # Compact rotations from the ordinary matrix exponential -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Motion

variable {ι : Type} [Fintype ι]

open scoped Matrix Matrix.Norms.Operator
open NormedSpace

variable [DecidableEq ι]

theorem exponential {H : ι → ι → ℂ} (h : opposite H = -H) :
    ∃ A, start A ∧ tangent A H ∧ ∀ t, Matrix.of (A t) ∈ Matrix.unitaryGroup ι ℂ := by
  let M := Matrix.of H
  let A : ℝ → ι → ι → ℂ := fun t i j ↦ exp (t • M) i j
  refine ⟨A,?_,?_,?_⟩
  · intro i j
    simp [A,exp_zero,Matrix.one_apply]
  · intro i j
    have hd := hasDerivAt_exp_smul_const M (0:ℝ)
    rw [zero_smul,exp_zero,one_mul] at hd
    exact (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
  intro t
  have he : Star.star M = -M := Matrix.ext fun i j ↦ congrFun (congrFun h i) j
  change exp (t • M) ∈ unitary (Matrix ι ι ℂ)
  have hc : ContinuousStar (Matrix ι ι ℂ) := ⟨continuous_id.matrix_conjTranspose⟩
  apply @exp_mem_unitary_of_mem_skewAdjoint _ _ _ _ _ hc
  rw [skewAdjoint.mem_iff,star_smul,star_trivial,he,smul_neg]

end Motion
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
