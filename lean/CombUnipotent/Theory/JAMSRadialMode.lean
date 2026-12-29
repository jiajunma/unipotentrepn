import CombUnipotent.Theory.JAMSEnergyPropagation

/-! # Nonvanishing for the matched rotation mode -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Set Filter Topology

theorem b_continuous : Continuous b :=
  Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))

theorem b_tends : Tendsto b atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
    simpa only [one_mul] using exponential_decay 2 1 (by norm_num)
  have hc := (Complex.continuous_ofReal.tendsto 0).comp h
  rw [Complex.ofReal_zero] at hc
  exact hc

theorem b_denominators {t : ℝ} (ht : 0 < t) :
    1 - b t ^ 2 ≠ 0 ∧ 1 + b t ≠ 0 := by
  constructor
  · rw [b_square, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith : -4 * t < 0)).ne'
  · rw [b, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    positivity

def modeP (z : ℂ) (t : ℝ) : ℂ := 4 * b t * z ^ 2 / (1 + b t) ^ 2

def modeQ (t : ℝ) : ℂ := 4 * b t ^ 2 / (1 - b t ^ 2)

theorem modeP_regular (z : ℂ) :
    ContinuousOn (modeP z) (Ioi 0) ∧ Tendsto (modeP z) atTop (𝓝 0) := by
  refine ⟨((continuous_const.mul b_continuous).mul continuous_const).continuousOn.div
    ((continuous_const.add b_continuous).pow 2).continuousOn
    (fun _ ht ↦ pow_ne_zero 2 (b_denominators ht).2), ?_⟩
  have h := ((b_tends.const_mul 4).mul_const (z ^ 2)).div
    ((b_tends.const_add 1).pow 2) (by norm_num)
  simp at h
  exact h

theorem modeQ_regular :
    ContinuousOn modeQ (Ioi 0) ∧ Tendsto modeQ atTop (𝓝 0) := by
  refine ⟨(continuous_const.mul (b_continuous.pow 2)).continuousOn.div
    (continuous_const.sub (b_continuous.pow 2)).continuousOn
    (fun _ ht ↦ (b_denominators ht).1), ?_⟩
  have h := ((b_tends.pow 2).const_mul 4).div
    (tendsto_const_nhds (x := (1 : ℂ)) |>.sub (b_tends.pow 2)) (by norm_num)
  simp at h
  exact h

/-- The radial equation is required only for strictly positive times.
The character derivative may vanish. -/
theorem boundary_nonzero (z : ℂ) (y v : ℝ → ℂ) (A B : ℂ)
    (hy : ∀ t, HasDerivAt y (v t) t) (h₀ : y 0 ≠ 0)
    (hv : ∀ t, 0 < t → HasDerivAt v (modeP z t * y t + modeQ t * (y t - v t)) t)
    (hA : ExpBound (-(3/2)) (fun t ↦ v t - A))
    (hB : ExpBound (-(3/2)) (fun t ↦ y t - (t : ℂ) * A - B)) :
    A ≠ 0 ∨ B ≠ 0 := by
  by_contra! h
  obtain ⟨rfl, rfl⟩ := h
  simp only [mul_zero, sub_zero] at hA hB
  obtain ⟨hp, hp'⟩ := modeP_regular z
  obtain ⟨hq, hq'⟩ := modeQ_regular
  exact h₀ (propagate_zero hy hv hp hq (energy_zero_tail hy hv hp' hq' hB hA))

end BMSZ.Theory.Paper.JAMS.RankTwo
