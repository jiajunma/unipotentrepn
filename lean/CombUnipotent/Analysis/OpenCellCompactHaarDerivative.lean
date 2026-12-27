import CombUnipotent.Analysis.OpenCellCompactHaarShift

/-! # A uniform lower bound for the partial Jacobian -/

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


theorem partial_right {F : A × E → E} {x : E} {k : A}
    (hh : DifferentiableAt ℝ F (k,x)) :
    HasFDerivAt (fun y ↦ F (k,y)) ((fderiv ℝ F (k,x)).comp (inr ℝ A E)) x := by
  have hz : HasFDerivAt (fun y ↦ (k,y)) (inr ℝ A E) x :=
    (hasFDerivAt_const (𝕜 := ℝ) k x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  exact hh.hasFDerivAt.comp x hz

theorem jacobian {F : A × E → E} (hd : ContDiffAt ℝ 1 F (1,0))
    (hid : ∀ᶠ x in 𝓝 (0:E), F (1,x) = x) :
    ∀ᶠ p in 𝓝 ((1:A),(0:E)), DifferentiableAt ℝ F p ∧
      1/2 < |((fderiv ℝ F p).comp (inr ℝ A E)).det| := by
  let L := fun p ↦ (fderiv ℝ F p).comp (inr ℝ A E)
  have hc : ContinuousAt L ((1:A),(0:E)) :=
    (hd.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have h₁ : ContinuousAt (fun p ↦ |(L p).det|) ((1:A),(0:E)) :=
    (continuous_det.continuousAt.comp hc).abs
  have he : L (1,0) = ContinuousLinearMap.id ℝ E :=
    (partial_right (hd.differentiableAt (by simp))).unique
      ((hasFDerivAt_id (𝕜 := ℝ) (0:E)).congr_of_eventuallyEq hid)
  have h₀ : 1/2 < |(L (1,0)).det| := by
    rw [he]
    change 1/2 < |LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)|
    rw [LinearMap.det_id]
    norm_num
  filter_upwards [hd.eventually (by simp),h₁.eventually (lt_mem_nhds h₀)] with p hp hp'
  exact ⟨hp.differentiableAt (by simp),hp'⟩

end MatrixBox

end Compact
end BMSZ.Analysis.OpenCell
