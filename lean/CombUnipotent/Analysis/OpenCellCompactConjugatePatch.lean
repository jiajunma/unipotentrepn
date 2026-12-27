import CombUnipotent.Analysis.OpenCellCompactCoordinatesIsometry

/-! # Global two-jets for germs of compact changes of coordinates -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace MatrixAdjoint
open OneParam
variable {K H : Type*} [Group K] [TopologicalSpace K] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup K] [IsTopologicalGroup H]
  {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {P : Set (ℝ → K)} {Y : Set (ℝ → H)}
  {u : E → H} {T : H →* (W →L[ℝ] W)} {i : K →* H}

omit [FiniteDimensional ℝ W] in
theorem patch {f : ℝ → E} (h : ContDiffAt ℝ 2 f 0) :
    ∃ g : ℝ → E, ContDiff ℝ 2 g ∧ g =ᶠ[𝓝 0] f := by
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp (h.eventually (by norm_num))
  let b : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let p := fun t : ℝ ↦ b t*t
  have hp : ContDiff ℝ 2 p := (b.contDiff (n := 2)).mul contDiff_id
  have hpr (t) : dist (p t) 0 < r := by
    by_cases h : dist t 0 < r
    · rw [dist_zero_right] at h
      rw [dist_zero_right,norm_mul,Real.norm_of_nonneg b.nonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) b.le_one) h
    · simp [p,b.zero_of_le_dist (not_lt.mp h),hr]
  refine ⟨f ∘ p,contDiff_iff_contDiffAt.mpr (fun t ↦ (hs (hpr t)).comp t hp.contDiffAt),?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) b.rIn_pos] with t ht
  simp [p,b.one_of_mem_closedBall ht]

end MatrixAdjoint

end Compact
end BMSZ.Analysis.OpenCell
