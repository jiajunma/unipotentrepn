import CombUnipotent.Theory.WavefrontExponentialTangent

/-! # The right logarithmic derivative at each parameter -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {g : E → C.realGroup}

def rightVelocity (g : E → C.realGroup) (x v : E) : Chart V :=
  matrixMul (fderiv ℝ (fun t ↦ groupMatrix (g t)) x v) (groupMatrix (g x)⁻¹)

variable (hg : ContDiff ℝ 1 (fun t ↦ groupMatrix (g t)))

include hg

theorem rightVelocity_center (x : E) :
    ContDiff ℝ 1 (fun t ↦ groupMatrix (g t * (g x)⁻¹)) := by
  simp only [groupMatrix_mul]
  exact matrixMul_contDiff hg contDiff_const

theorem rightVelocity_deriv (x v : E) :
    fderiv ℝ (fun t ↦ groupMatrix (g t * (g x)⁻¹)) x v = rightVelocity g x v := by
  simp only [groupMatrix_mul]
  have hc : DifferentiableAt ℝ (fun _ : E ↦ groupMatrix (g x)⁻¹) x := differentiableAt_const _
  rw [matrixMul_derivative (hg.differentiable one_ne_zero x) hc,
    matrix_constant_deriv,matrixMul_zero_right,zero_add]
  rfl

theorem rightVelocity_real (x v : E) : rightVelocity g x v ∈ realLie C := by
  rw [← rightVelocity_deriv hg]
  exact groupVelocity_real (rightVelocity_center hg x) (mul_inv_cancel _) _

theorem rightVelocity_continuous (v : E) : Continuous (fun x ↦ rightVelocity g x v) := by
  have hd := hg.continuous_fderiv (by simp)
  have hf := matrixBilinear.continuous.comp (hd.clm_apply (continuous_const (y := v)))
  exact hf.clm_apply (groupInverse_contDiff hg).continuous

theorem groupConj_velocity (y : Chart V) (x v : E) :
    fderiv ℝ (fun t ↦ groupConj (g t) y) x v =
      orbitDifferential (chart.symm (groupConj (g x) y)) (rightVelocity g x v) := by
  have h := groupConj_at_one (rightVelocity_center hg x) (mul_inv_cancel _) (groupConj (g x) y) v
  rw [rightVelocity_deriv hg] at h
  simpa only [← groupConj_mul,inv_mul_cancel_right] using h

end BMSZ.Theory.WavefrontRow.Incidence.Germs
