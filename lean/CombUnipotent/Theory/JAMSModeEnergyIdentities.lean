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

theorem energy_lower_bound (y v w : ℂ) (M : ℝ) (hM : 0 ≤ M) (hw : ‖w‖ ≤ M * (2 * ‖y‖ + ‖v‖)) :
    0 ≤ (1 + 4 * M) * (‖y‖ ^ 2 + ‖v‖ ^ 2) + (2 * inner ℝ y v + 2 * inner ℝ v w) := by
  have h1 := (abs_le.mp (abs_real_inner_le_norm y v)).1
  have h2 := (abs_le.mp (abs_real_inner_le_norm v w)).1
  have h3 := mul_le_mul_of_nonneg_right hw (norm_nonneg v)
  nlinarith [sq_nonneg (‖y‖ - ‖v‖), mul_nonneg hM (sq_nonneg (‖y‖ - ‖v‖)), mul_nonneg hM (sq_nonneg ‖y‖)]

theorem energy_decay_bound (y v : ℂ) (C D t : ℝ) (hy : ‖y‖ ≤ C * Real.exp (-(3/2) * t))
    (hv : ‖v‖ ≤ D * Real.exp (-(3/2) * t)) :
    Real.exp (2 * t) * (‖y‖ ^ 2 + ‖v‖ ^ 2) ≤ (C ^ 2 + D ^ 2) * Real.exp (-1 * t) := by
  have hy2 : ‖y‖ ^ 2 ≤ (C * Real.exp (-(3/2) * t)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg y) hy 2
  have hv2 : ‖v‖ ^ 2 ≤ (D * Real.exp (-(3/2) * t)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg v) hv 2
  have hadd : ‖y‖ ^ 2 + ‖v‖ ^ 2 ≤
      (C * Real.exp (-(3/2) * t)) ^ 2 + (D * Real.exp (-(3/2) * t)) ^ 2 :=
    add_le_add hy2 hv2
  have hmul := mul_le_mul_of_nonneg_left hadd (Real.exp_pos (2 * t)).le
  have hexp : Real.exp (2 * t) * Real.exp (-(3/2) * t) ^ 2 = Real.exp (-1 * t) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (2 * t) * (‖y‖ ^ 2 + ‖v‖ ^ 2) ≤
        Real.exp (2 * t) *
          ((C * Real.exp (-(3/2) * t)) ^ 2 + (D * Real.exp (-(3/2) * t)) ^ 2) := hmul
    _ = (C ^ 2 + D ^ 2) * (Real.exp (2 * t) * Real.exp (-(3/2) * t) ^ 2) := by ring
    _ = (C ^ 2 + D ^ 2) * Real.exp (-1 * t) := by rw [hexp]

theorem zero_at_origin (y : ℝ → ℂ) (hy : ContinuousAt y 0) (h : ∀ t, 0 < t → y t = 0) :
    y 0 = 0 := by
  have hzero : Filter.Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    intro s hs
    apply mem_of_superset (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
    intro t ht
    change y t ∈ s
    rw [h t ht]
    exact mem_of_mem_nhds hs
  exact tendsto_nhds_unique (Filter.Tendsto.mono_left hy nhdsWithin_le_nhds) hzero

end BMSZ.Theory.Paper.JAMS.RankTwo
