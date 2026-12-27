import CombUnipotent.Analysis.OpenCellCompactHaarUniform

/-! # Change of variables on small pieces of a product chart -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace MatrixBox
open ContinuousLinearMap
variable {K A E : Type*} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [NormedRing A] [NormedAlgebra ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : K →* A} {u : E → K} {v : A → E}
variable [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {s t D : Set E}


theorem change (g : K) (h : Shift u s t g) (hu : Continuous u)
    (ht : IsCompact t) (hD : IsCompact D) (hDs : D ⊆ s)
    (f : C(K,ℝ)) (hf : ∀ k, 0 ≤ f k) :
    1/2 * (∫ x in D, f (u x) ∂μ) ≤ ∫ y in t, f (g*u y) ∂μ := by
  obtain ⟨a,b,hi,hm,h⟩ := h
  let F := fun y ↦ f (g*u y)
  have hF : IntegrableOn F t μ :=
    ContinuousOn.integrableOn_compact ht (f.continuous.comp (continuous_const.mul hu)).continuousOn
  have hj (x) (hx : x ∈ D) : HasFDerivWithinAt a (b x) D x :=
    (h x (hDs hx)).2.1.hasFDerivWithinAt
  have ha : a '' D ⊆ t := (hm.mono_left hDs).image_subset
  have hb := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hD.measurableSet
    hj (hi.mono hDs) F).mp (hF.mono_set ha)
  refine le_trans ?_ (setIntegral_mono_set hF (Eventually.of_forall fun _ ↦ hf _)
    (Eventually.of_forall fun _ ↦ @ha _))
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hD.measurableSet hj (hi.mono hDs) F,
    ← integral_const_mul]
  apply setIntegral_mono_on (ContinuousOn.integrableOn_compact hD
    (continuous_const.mul (f.continuous.comp hu)).continuousOn) hb hD.measurableSet
  intro x hx
  change _ ≤ _ * f (g*u (a x))
  rw [(h x (hDs hx)).1]
  exact mul_le_mul_of_nonneg_right (h x (hDs hx)).2.2.le (hf _)

end MatrixBox

end Compact
end BMSZ.Analysis.OpenCell
