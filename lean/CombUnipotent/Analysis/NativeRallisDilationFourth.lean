import CombUnipotent.Analysis.NativeRallisDilationSector

/-! # Fourth powers of inducing characters and normalized sections -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical


def Fourth (z : ℂ) : Prop := z^4 = (‖z‖ : ℂ)^4

namespace Fourth
variable {z w : ℂ}

theorem real (h : z = (‖z‖ : ℂ)) : Fourth z := congrArg (· ^ 4) h

theorem root (h : z^4 = 1) : Fourth z := by
  unfold Fourth
  rw [← Complex.ofReal_pow,← norm_pow,h,norm_one,Complex.ofReal_one]

theorem inv (h : Fourth z) : Fourth z⁻¹ := by
  unfold Fourth at *
  rw [norm_inv,Complex.ofReal_inv,inv_pow,inv_pow,h]

theorem mul (h : Fourth z) (g : Fourth w) : Fourth (z*w) := by
  unfold Fourth at *
  rw [norm_mul,Complex.ofReal_mul,mul_pow,mul_pow,h,g]

theorem div (h : Fourth z) (g : Fourth w) : Fourth (z/w) := by
  rw [div_eq_mul_inv]
  exact h.mul g.inv

theorem right_half (h : Fourth z) (hz : z ≠ 0) (hw : 0 < (w^4).re) :
    0 < ((z*w)^4).re := by
  unfold Fourth at h
  rw [mul_pow,h,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  exact mul_pos (pow_pos (norm_pos_iff.mpr hz) _) hw

end Fourth

theorem size_of_fourth (z : ℂ) (h : 1/2 < (z^4).re) : 1/2 ≤ ‖z‖ ∧ 0 < (z^4).re := by
  refine ⟨?_,by linarith⟩
  have hh := h.trans_le (Complex.re_le_norm (z^4))
  rw [norm_pow] at hh
  by_contra! hl
  have ht := pow_le_pow_left₀ (norm_nonneg z) hl.le 4
  exact (not_lt.mpr (ht.trans (by norm_num : ((1:ℝ)/2)^4 ≤ 1/2))) hh

theorem positive_ball :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℂ × ℂ, dist p (1,1) < ε → 1/2 < (p.1^4 * p.2).re := by
  let f : ℂ × ℂ → ℝ := fun p ↦ (p.1^4 * p.2).re
  have hc : Continuous f := ((continuous_fst.pow 4).mul continuous_snd).re
  have h : (1:ℝ)/2 < f (1,1) := by simp [f]; norm_num
  have he : {p | (1:ℝ)/2 < f p} ∈ 𝓝 ((1,1) : ℂ × ℂ) :=
    (isOpen_lt continuous_const hc).mem_nhds h
  obtain ⟨ε,hε,he'⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨ε,hε,fun p hp ↦ he' (Metric.mem_ball.mpr hp)⟩

theorem good_near_one :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (z w : ℂ), ‖z-1‖ < ε → ‖w^4-1‖ < ε →
      1/2 ≤ ‖z*w‖ ∧ 0 < ((z*w)^4).re := by
  obtain ⟨ε,hε,h⟩ := positive_ball
  refine ⟨ε,hε,fun z w hz hw ↦ size_of_fourth (z*w) ?_⟩
  rw [mul_pow]
  apply h (z,w^4)
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨(dist_eq_norm z 1).trans_lt hz,(dist_eq_norm (w^4) 1).trans_lt hw⟩

end BMSZ.Analysis.StarExact.Dilation
