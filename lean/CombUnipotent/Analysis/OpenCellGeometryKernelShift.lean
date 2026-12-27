import CombUnipotent.Analysis.OpenCellGeometryKernel

/-! # Strong translation continuity from compact convergence and one extra weight -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology Real
open scoped NNReal SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem continuous_shift (f : 𝓢(V,ℂ)) : Continuous (fun y ↦ shift y f) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  refine ((schwartz_withSeminorms ℂ V ℂ).tendsto_nhds (fun z ↦ shift z f) _).mpr ?_
  rintro ⟨k,n⟩ ε hε
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  let d := fun z x : V ↦ iteratedFDeriv ℝ n f (x-z)
  let A (z : V) := wt z ^ (k+1) * jet (k+1) n f
  let C := A y + 1
  let R := (C+C)/δ
  have ha : ∀ᶠ z in 𝓝 y, A z < C := by
    have h : Continuous A := by unfold A wt; fun_prop
    exact h.continuousAt.eventually (gt_mem_nhds (lt_add_of_pos_right _ one_pos))
  have hh : Continuous (fun t : V × V ↦ ‖t.2‖^k * ‖d t.1 t.2 - d y t.2‖) := by
    have h := (f.smooth n).continuous_iteratedFDeriv'
    exact (continuous_snd.norm.pow _).mul ((h.comp (continuous_snd.sub continuous_fst)).sub
      (h.comp (continuous_snd.sub continuous_const))).norm
  have hK : ∀ᶠ z in 𝓝 y, ∀ x ∈ Metric.closedBall (0 : V) R,
      ‖x‖^k * ‖d z x - d y x‖ < δ := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro x _
    exact (isOpen_lt hh (continuous_const (y := δ))).mem_nhds (x := (y,x)) (by simp [hδ])
  have hB (z) (hz : A z < C) (x) : ‖x‖^(k+1) * ‖d z x‖ ≤ C := by
    have e := SchwartzMap.le_seminorm ℂ (k+1) n (shift z f) x
    rw [shift_deriv] at e
    exact e.trans ((seminorm_shift _ _ _ _).trans hz.le)
  filter_upwards [hK,ha] with z hz hb
  refine (SchwartzMap.seminorm_le_bound ℂ k n (shift z f - shift y f) hδ.le ?_).trans_lt
    (half_lt_self hε)
  intro x
  change ‖x‖^k * ‖iteratedFDeriv ℝ n (⇑(shift z f) - ⇑(shift y f)) x‖ ≤ δ
  rw [iteratedFDeriv_sub_apply ((shift z f).smooth n).contDiffAt
    ((shift y f).smooth n).contDiffAt,shift_deriv,shift_deriv]
  by_cases hx : x ∈ Metric.closedBall (0 : V) R
  · exact (hz x hx).le
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  have he : C+C < ‖x‖ * δ := (div_lt_iff₀ hδ).mp hx
  have hw : ‖x‖ * (‖x‖^k * ‖d z x - d y x‖) < ‖x‖ * δ := by
    rw [← mul_assoc,← pow_succ']
    refine lt_of_le_of_lt ?_ he
    refine le_trans ?_ (add_le_add (hB z hb x) (hB y ha.self_of_nhds x))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
  exact (lt_of_mul_lt_mul_left hw (norm_nonneg x)).le

theorem continuous_shift_joint : Continuous (fun z : V × 𝓢(V,ℂ) ↦ shift z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let L (z : V × 𝓢(V,ℂ)) := shift z.1 (z.2 - p.2)
  have hL : Tendsto L (𝓝 p) (𝓝 0) := by
    apply ((schwartz_withSeminorms ℂ V ℂ).tendsto_nhds L _).mpr
    rintro ⟨k,n⟩ ε hε
    let a (z : V × 𝓢(V,ℂ)) := wt z.1 ^ k * jet k n (z.2-p.2)
    have ha : Continuous a :=
      ((continuous_const.add continuous_fst.norm).pow k).mul
        ((continuous_jet _ _).comp (continuous_snd.sub continuous_const))
    filter_upwards [ha.continuousAt.eventually (gt_mem_nhds (show a p < ε by simp [a,hε]))]
      with z hz
    rw [sub_zero]
    exact (seminorm_shift _ _ _ _).trans_lt hz
  have h := hL.add (((continuous_shift p.2).comp continuous_fst).tendsto p)
  simpa only [L,Function.comp_def,map_sub,sub_add_cancel,zero_add,ContinuousAt] using h

end BMSZ.Analysis.OpenCell.Kernel
