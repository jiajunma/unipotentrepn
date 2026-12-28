import CombUnipotent.Theory.WavefrontExponentialProduct

/-! # Inversion and the conjugation derivative at the identity -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {g : E → C.realGroup}

omit [FiniteDimensional ℂ V] in
theorem matrix_constant_deriv (x v : E) (d : Chart V) :
    fderiv ℝ (fun _ : E ↦ d) x v = 0 := by
  rw [fderiv_fun_const]
  rfl

variable (hg : ContDiff ℝ 1 (fun t ↦ groupMatrix (g t))) (hx : g x = 1)

include hg hx

theorem groupInverse_at_one (v : E) :
    fderiv ℝ (fun t ↦ groupMatrix (g t)⁻¹) x v =
      -fderiv ℝ (fun t ↦ groupMatrix (g t)) x v := by
  have he := matrixMul_derivative (hg.differentiable one_ne_zero x)
    ((groupInverse_contDiff hg).differentiable one_ne_zero x) v
  simp only [← groupMatrix_mul,mul_inv_cancel,matrix_constant_deriv,
    hx,inv_one,groupMatrix_one_mul,groupMatrix_mul_one] at he
  exact eq_neg_of_add_eq_zero_left he.symm

theorem groupConj_at_one (y : Chart V) (v : E) :
    fderiv ℝ (fun t ↦ groupConj (g t) y) x v =
      orbitDifferential (chart.symm y) (fderiv ℝ (fun t ↦ groupMatrix (g t)) x v) := by
  have hd := hg.differentiable one_ne_zero x
  have hc : DifferentiableAt ℝ (fun _ : E ↦ y) x := differentiableAt_const _
  simp only [groupConj_matrix]
  rw [matrixMul_derivative (matrixMul_differentiable hd hc)
    ((groupInverse_contDiff hg).differentiable one_ne_zero x),
    matrixMul_derivative hd hc,groupInverse_at_one hg hx,hx,inv_one,
    matrix_constant_deriv,matrixMul_zero_right,zero_add,
    groupMatrix_one_mul,groupMatrix_mul_one]
  generalize fderiv ℝ (fun t ↦ groupMatrix (g t)) x v = a
  obtain ⟨A,rfl⟩ := chart.surjective a
  obtain ⟨Y,rfl⟩ := chart.surjective y
  rw [← map_neg,matrixMul_apply,matrixMul_apply,LinearEquiv.symm_apply_apply,
    orbitDifferential_eval,mul_neg,map_neg,map_sub]
  abel

end BMSZ.Theory.WavefrontRow.Incidence.Germs
