import CombUnipotent.Analysis.OpenCellCompactModulusMatrix

/-! # Differentiation of zero extensions across arbitrary closed sets -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension

/-- The closed set of zeroes may have infinitely many components. -/
theorem across {f g : ℝ → ℂ} (hf : Continuous f) (hg : ContinuousAt g 0)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hd : ∀ t, f t ≠ 0 → HasDerivAt f (g t) t) : HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp ((Metric.tendsto_nhds.mp hg) ε hε)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  let y := fun s : ℝ ↦ (1-s)*t
  let u := f ∘ y
  have hc : Continuous u := hf.comp ((continuous_const.sub continuous_id).mul continuous_const)
  have hu : u 1 = 0 := by simp [u,y,hf₀]
  obtain ⟨a,⟨ha,he⟩,hl⟩ := (isCompact_Icc.inter_right (isClosed_eq hc
    (continuous_const (y := (0 : ℂ))))).exists_isLeast
      (show (Set.Icc (0 : ℝ) 1 ∩ {s | u s = 0}).Nonempty from ⟨1,⟨zero_le_one,le_rfl⟩,hu⟩)
  have hb (s) (hs : s ∈ Set.Ico 0 a) : ‖y s‖ ≤ ‖t‖ := by
    rw [show y s = _ from rfl,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (hs.2.le.trans ha.2))]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs.1)
  let v := fun s ↦ (-t) • g (y s)
  have hv (s) (hs : s ∈ Set.Ico 0 a) : HasDerivWithinAt u (v s) (Set.Ici s) s := by
    have hn : f (y s) ≠ 0 := fun hz ↦ hs.2.not_ge (hl ⟨⟨hs.1,hs.2.le.trans ha.2⟩,hz⟩)
    have hy : HasDerivAt y (-t) s := by
      simpa [y] using ((hasDerivAt_id' s).const_sub 1).mul_const t
    exact ((hd (y s) hn).scomp s hy).hasDerivWithinAt
  have hh (s) (hs : s ∈ Set.Ico 0 a) : ‖v s‖ ≤ ε * ‖t‖ := by
    have hy : dist (y s) 0 < r := by
      rw [dist_zero_right]
      exact (hb s hs).trans_lt (by simpa [Metric.mem_ball] using ht)
    have hh : ‖g (y s)‖ < ε := by simpa only [hg₀,dist_zero_right] using h hy
    rw [show v s = _ from rfl,norm_smul,norm_neg,mul_comm]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
  have hm := norm_image_sub_le_of_norm_deriv_right_le_segment hc.continuousOn hv hh a ⟨ha.1,le_rfl⟩
  change u a = 0 at he
  rw [he,zero_sub,norm_neg,sub_zero] at hm
  have h0 : u 0 = f t := by simp [u,y]
  rw [zero_add,hf₀,smul_zero,sub_zero,sub_zero,← h0]
  exact hm.trans (mul_le_of_le_one_right (by positivity) ha.2)

end Extension
end Compact
end BMSZ.Analysis.OpenCell
