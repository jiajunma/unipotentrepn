import CombUnipotent.Theory.WavefrontFrameInverse

/-! # The derivative of the compact incidence action -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem compactConj_leibniz (k : C.compactGroup) (x d a : Chart V) :
    matrixMul (matrixMul (compactMatrix k) x) (-matrixMul a (compactMatrix k⁻¹)) +
      matrixMul (matrixMul (compactMatrix k) d +
        matrixMul (matrixMul (compactMatrix k) a) x) (compactMatrix k⁻¹) =
      compactConj k (d + orbitDifferential (chart.symm x) a) := by
  rw [compactConj_matrix]
  change _ = matrixMul (matrixMul (compactMatrix k)
    (d + chart (chart.symm a * chart.symm x - chart.symm x * chart.symm a))) _
  simp only [matrixMul,map_add,map_sub,map_neg,LinearEquiv.symm_apply_apply,mul_neg,
    add_mul,mul_add,sub_mul,mul_sub,mul_assoc]
  abel

theorem compactConj_differentiable {k : E → C.compactGroup} {X : E → Chart V}
    (hk : DifferentiableAt ℝ (fun t ↦ compactMatrix (k t)) x)
    (hx : DifferentiableAt ℝ X x) :
    DifferentiableAt ℝ (fun t ↦ compactConj (k t) (X t)) x := by
  simp only [compactConj_matrix]
  exact matrixMul_differentiable (matrixMul_differentiable hk hx) (compactInverse_diff hk)

theorem compactConj_deriv {k : E → C.compactGroup} {X : E → Chart V}
    (hk : DifferentiableAt ℝ (fun t ↦ compactMatrix (k t)) x)
    (hx : DifferentiableAt ℝ X x) (v : E) (a : realLie C)
    (ha : fderiv ℝ (fun t ↦ compactMatrix (k t)) x v = matrixMul (compactMatrix (k x)) a.val) :
    fderiv ℝ (fun t ↦ compactConj (k t) (X t)) x v =
      compactConj (k x) (fderiv ℝ X x v + orbitDifferential (chart.symm (X x)) a.val) := by
  simp only [compactConj_matrix]
  rw [matrixMul_derivative (matrixMul_differentiable hk hx) (compactInverse_diff hk),
    matrixMul_derivative hk hx,compactInverse_deriv hk v a ha,ha,← compactConj_matrix]
  exact compactConj_leibniz _ _ _ _

end BMSZ.Theory.WavefrontRow.Incidence.Germs
