import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Comparison estimates for the singular mode equation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Set Filter Topology
open scoped RealInnerProductSpace

theorem energy_derivative (y v : ℝ → ℂ) (w : ℂ) (t : ℝ) (hy : HasDerivAt y (v t) t)
    (hv : HasDerivAt v w t) :
    HasDerivAt (fun x ↦ ‖y x‖ ^ 2 + ‖v x‖ ^ 2) (2 * inner ℝ (y t) (v t) + 2 * inner ℝ (v t) w) t := by exact hy.norm_sq.add hv.norm_sq

theorem acceleration_bound (y v p q : ℂ) (M : ℝ) (hp : ‖p‖ ≤ M) (hq : ‖q‖ ≤ M) :
    ‖p * y + q * (y - v)‖ ≤ M * (2 * ‖y‖ + ‖v‖) := by
  have hM : 0 ≤ M := le_trans (norm_nonneg p) hp
  calc
    ‖p * y + q * (y - v)‖ ≤ ‖p * y‖ + ‖q * (y - v)‖ := norm_add_le _ _
    _ = ‖p‖ * ‖y‖ + ‖q‖ * ‖y - v‖ := by rw [norm_mul, norm_mul]
    _ ≤ M * ‖y‖ + M * (‖y‖ + ‖v‖) :=
      add_le_add (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
        (mul_le_mul hq (norm_sub_le y v) (norm_nonneg _) hM)
    _ = M * (2 * ‖y‖ + ‖v‖) := by ring

theorem zero_from_weighted_bound (u : ℝ → ℝ) (a C : ℝ) (hu : 0 ≤ u a)
    (h : ∀ b, a ≤ b → Real.exp (C * a) * u a ≤ Real.exp (C * b) * u b)
    (hl : Tendsto (fun t ↦ Real.exp (C * t) * u t) atTop (𝓝 0)) :
    u a = 0 := by
  have hbound : Real.exp (C * a) * u a ≤ 0 :=
    ge_of_tendsto hl ((eventually_ge_atTop a).mono fun b hb => h b hb)
  by_contra hn
  exact (not_lt_of_ge hbound) (mul_pos (Real.exp_pos _) (lt_of_le_of_ne hu (Ne.symm hn)))

theorem interval_majorant (p q : ℝ → ℂ) (hp : ContinuousOn p (Ioi 0))
    (hq : ContinuousOn q (Ioi 0)) (a b : ℝ) (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ‖p t‖ ≤ M ∧ ‖q t‖ ≤ M := by
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ ht => lt_of_lt_of_le ha ht.1
  have hcont : ContinuousOn (fun t => ‖p t‖ + ‖q t‖) (Icc a b) :=
    (hp.norm.mono hsub).add (hq.norm.mono hsub)
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht
  have hsum : ‖p t‖ + ‖q t‖ ≤ C :=
    hC (mem_image_of_mem (fun s => ‖p s‖ + ‖q s‖) ht)
  have hmax : C ≤ max C 0 := le_max_left _ _
  constructor
  · linarith [norm_nonneg (q t)]
  · linarith [norm_nonneg (p t)]

theorem mode_equation (b z y v x w : ℂ) (h1 : 1 - b ^ 2 ≠ 0) (h2 : 1 + b ≠ 0)
    (hx : (1 - b ^ 2) * x = (1 - b) * z * y) (hw : (1 - b ^ 2) * w = (1 - b) * z * x + v - y) :
    4 * b * z * x - 4 * b ^ 2 * w = 4 * b * z ^ 2 / (1 + b) ^ 2 * y + 4 * b ^ 2 / (1 - b ^ 2) * (y - v) := by
  have hxe : x = z * y / (1 + b) := by
    apply mul_left_cancel₀ h1
    rw [hx]
    field_simp
    <;> ring
  have hwe : w = ((1 - b) * z * x + v - y) / (1 - b ^ 2) := by
    apply (eq_div_iff h1).2
    rw [mul_comm w, hw]
  rw [hwe, hxe]
  field_simp
  <;> ring

end BMSZ.Theory.Paper.JAMS.RankTwo
