import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exponential comparison and affine remainders -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Set Filter Topology

theorem decaying_increment (f g : ℝ → ℂ) (a C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (hd : ∀ s, HasDerivAt f (g s) s) (hg : ∀ t, 0 ≤ t → ‖g t‖ ≤ C * Real.exp (-a * t))
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖f s - f t‖ ≤ (C / a) * Real.exp (-a * s) := by
  calc
    ‖f s - f t‖ ≤ (C / a) * (Real.exp (-a * s) - Real.exp (-a * t)) := by
      apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := fun x => f s - f x) (f' := fun x => -g x)
        (a := s) (b := t)
        (B := fun x => (C / a) * (Real.exp (-a * s) - Real.exp (-a * x)))
        (B' := fun x => C * Real.exp (-a * x))
      · intro x _
        exact ((hd x).const_sub (f s)).continuousAt.continuousWithinAt
      · intro x _
        exact ((hd x).const_sub (f s)).hasDerivWithinAt
      · simp
      · intro x
        convert ((((hasDerivAt_id' x).const_mul (-a)).exp).const_sub
          (Real.exp (-a * s))).const_mul (C / a) using 1
        field_simp [ha.ne']
        <;> ring
      · intro x hx
        simpa only [norm_neg] using hg x (hs.trans hx.1)
      · exact ⟨hst, le_rfl⟩
    _ ≤ (C / a) * Real.exp (-a * s) := by
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (Real.exp_pos _).le) (div_nonneg hC ha.le)

theorem integer_limit (f : ℝ → ℂ) (b : ℝ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖f s - f t‖ ≤ b s) :
    ∃ c : ℂ, Tendsto (fun n : ℕ ↦ f n) atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_tendsto_0' (fun n : ℕ ↦ b n)
  · intro n m hnm
    rw [dist_eq_norm]
    exact h _ _ (Nat.cast_nonneg n) (by exact_mod_cast hnm)
  · exact hb.comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)

theorem relax_exponent (a b C t : ℝ) (hab : a ≤ b) (hC : 0 ≤ C) (ht : 0 ≤ t) :
    C * Real.exp (a * t) ≤ C * Real.exp (b * t) := by
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab ht)) hC

end BMSZ.Theory.Paper.JAMS.RankTwo
