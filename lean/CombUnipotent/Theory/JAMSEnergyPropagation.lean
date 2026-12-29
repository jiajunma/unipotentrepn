import CombUnipotent.Theory.JAMSRadialEstimate
import CombUnipotent.Theory.JAMSModeEnergy
import CombUnipotent.Theory.JAMSModeEnergyProofs
import CombUnipotent.Theory.JAMSModeEnergyIdentities

/-! # Propagation from infinity for a singular equation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Set Filter Topology

def energy (y v : ℝ → ℂ) (t : ℝ) : ℝ := ‖y t‖ ^ 2 + ‖v t‖ ^ 2

theorem energy_nonneg (y v : ℝ → ℂ) (t : ℝ) : 0 ≤ energy y v t :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

variable {y v p q : ℝ → ℂ}
  (hy : ∀ t, HasDerivAt y (v t) t)
  (hv : ∀ t, 0 < t → HasDerivAt v (p t * y t + q t * (y t - v t)) t)

theorem energy_tends (ey : ExpBound (-(3/2)) y) (ev : ExpBound (-(3/2)) v) :
    Tendsto (fun t ↦ Real.exp (2 * t) * energy y v t) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := ey
  obtain ⟨D, _, hD⟩ := ev
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (exponential_decay 1 (C ^ 2 + D ^ 2) (by norm_num))
    (.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le (energy_nonneg y v t)) ?_
  exact (eventually_ge_atTop 0).mono fun t ht ↦
    energy_decay_bound _ _ C D t (hC t ht) (hD t ht)

include hy hv in
theorem energy_compare {a c M : ℝ} (ha : 0 < a) (hc : a ≤ c) (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc a c, ‖p t‖ ≤ M ∧ ‖q t‖ ≤ M) :
    Real.exp ((1 + 4 * M) * a) * energy y v a ≤
      Real.exp ((1 + 4 * M) * c) * energy y v c := by
  let w := fun t ↦ p t * y t + q t * (y t - v t)
  let d := fun t ↦ 2 * inner ℝ (y t) (v t) + 2 * inner ℝ (v t) (w t)
  have hm := weighted_monotone (energy y v) d a c (1 + 4 * M)
    (fun t ht ↦ energy_derivative y v (w t) t (hy t) (hv t (ha.trans_le ht.1)))
    (fun t ht ↦ energy_lower_bound _ _ _ M hM
      (acceleration_bound _ _ _ _ M (hb t ht).1 (hb t ht).2))
  exact hm (left_mem_Icc.mpr hc) (right_mem_Icc.mpr hc) hc

include hy hv in
theorem energy_zero_tail (hp : Tendsto p atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    (ey : ExpBound (-(3/2)) y) (ev : ExpBound (-(3/2)) v) :
    ∀ᶠ a in atTop, energy y v a = 0 := by
  have hp' : ∀ᶠ t in atTop, ‖p t‖ ≤ 1/4 :=
    hp.norm.eventually (ge_mem_nhds (by rw [norm_zero]; norm_num))
  have hq' : ∀ᶠ t in atTop, ‖q t‖ ≤ 1/4 :=
    hq.norm.eventually (ge_mem_nhds (by rw [norm_zero]; norm_num))
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hp'.and hq')
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop A] with a ha ha'
  apply zero_from_weighted_bound _ _ 2 (energy_nonneg y v a) _ (energy_tends ey ev)
  intro c hc
  have h := energy_compare hy hv (M := 1/4) ha hc (by norm_num)
    (fun t ht ↦ hA t (ha'.trans ht.1))
  rwa [show (1 + 4 * (1/4) : ℝ) = 2 by norm_num] at h

include hy hv in
/-- No estimate on the singular coefficients at zero is needed. -/
theorem propagate_zero (hp : ContinuousOn p (Ioi 0)) (hq : ContinuousOn q (Ioi 0))
    (he : ∀ᶠ a in atTop, energy y v a = 0) : y 0 = 0 := by
  refine zero_at_origin y (hy 0).continuousAt ?_
  intro a ha
  obtain ⟨c, hc, h⟩ := ((eventually_ge_atTop a).and he).exists
  obtain ⟨M, hM, hb⟩ := interval_majorant p q hp hq a c ha
  have hle := energy_compare hy hv ha hc hM hb
  rw [h, mul_zero] at hle
  by_contra hn
  have he' : 0 < energy y v a :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hn)) (sq_nonneg _)
  exact (mul_pos (Real.exp_pos _) he').not_ge hle

end BMSZ.Theory.Paper.JAMS.RankTwo
