import CombUnipotent.Analytic.UnitCurveIntegration
import CombUnipotent.Analytic.UnitPathConnected
import CombUnipotent.Analytic.UnitData
import CombUnipotent.Analytic.UnitHomGerms

/-! # Local logarithms and continuation of exponential line germs -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_log_at_one {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] :
    ∃ l : R → R, l 1 = 0 ∧ HasFDerivAt l (ContinuousLinearMap.id ℂ R) 1 ∧ (∀ᶠ x in 𝓝 (1 : R), NormedSpace.exp (l x) = x) ∧ (∀ᶠ x in 𝓝 (0 : R), l (NormedSpace.exp x) = x) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  have h : HasStrictFDerivAt (NormedSpace.exp : R → R)
      (↑(ContinuousLinearEquiv.refl ℂ R) : R →L[ℂ] R) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℂ)
  refine ⟨h.localInverse NormedSpace.exp (ContinuousLinearEquiv.refl ℂ R) 0, ?_, ?_, ?_, ?_⟩
  · have ht := h.localInverse_apply_image
    rw [NormedSpace.exp_zero] at ht
    exact ht
  · have ht := h.to_localInverse.hasFDerivAt
    rw [NormedSpace.exp_zero] at ht
    exact ht
  · have ht := h.eventually_right_inverse
    rw [NormedSpace.exp_zero] at ht
    exact ht
  · exact h.eventually_left_inverse

theorem unit_germ_forces_lines {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S)
    (he : ∀ᶠ x in 𝓝 (0 : R), φ (unitExp x) = unitExp (A x)) (x : R) :
    φ (unitExp x) = unitExp (A x) := by
  have hc : ContinuousAt (fun z : ℂ => z • x) 0 :=
    continuousAt_id.smul continuousAt_const
  have ht : Tendsto (fun z : ℂ => z • x) (𝓝 0) (𝓝 (0 : R)) := by
    simpa only [zero_smul] using hc.tendsto
  have hg : ∀ᶠ z : ℂ in 𝓝 0, φ (unitExp (z • x)) = unitExp (z • A x) := by
    filter_upwards [ht.eventually he] with z hz
    change φ (unitExp (z • x)) = unitExp (A (z • x)) at hz
    rw [map_smul] at hz
    exact hz
  have hd := unit_hom_curve_unique φ x hg
  simpa only [one_smul] using unit_hom_line_of_deriv φ x (A x) hd (1 : ℂ)

end BMSZ.Counting.Analytic
