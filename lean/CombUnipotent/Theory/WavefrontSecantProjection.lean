import CombUnipotent.Theory.WavefrontSecantContinuity

/-! # An elementary test for injectivity of a projected secant -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace F] (K : Submodule ℝ E)

def secantError (A : E →L[ℝ] E) : E →L[ℝ] E :=
  let B := A - (2 : ℝ) • ContinuousLinearMap.id ℝ E
  (K.subtypeL.comp (K.orthogonalProjectionOnto.comp B)) - B

theorem secantError_continuous : Continuous (secantError K) :=
  (continuous_const.clm_comp (continuous_const.clm_comp
    (continuous_id.sub continuous_const))).sub (continuous_id.sub continuous_const)

theorem secantError_scalar : secantError K ((2 : ℝ) • ContinuousLinearMap.id ℝ E) = 0 := by
  simp [secantError]

theorem projection_eq_zero {A : E →L[ℝ] E} (h : ‖secantError K A‖ < 2)
    {d : E} (ha : A d ∈ K) (hd : K.orthogonalProjectionOnto d = 0) : d = 0 := by
  have he : secantError K A d = (2 : ℝ) • d := by
    have hp : K.orthogonalProjectionOnto (A d) = ⟨A d,ha⟩ :=
      K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A d,ha⟩
    change (K.orthogonalProjectionOnto (A d - (2 : ℝ) • d)).val - (A d - (2 : ℝ) • d) = _
    rw [map_sub,map_smul,hd,smul_zero,sub_zero,hp]
    exact sub_sub_cancel _ _
  by_contra hn
  have hl := ((secantError K A).le_opNorm d).trans_lt
    (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hn))
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hl
  exact lt_irrefl _ hl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
