import CombUnipotent.Analysis.NativeRallisSourceVelocity

/-! # Translation estimates of first order at the identity -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polar.Lie Theory.GoodOscillator

variable {A : ClassicalGroup}

theorem factor_lip (d : A.CoverData) (X : tangentSpace A) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ), factor A (motion d X t)^n ≤ 1 + C * |t| := by
  obtain ⟨L,hL⟩ := (matrix_velocity d X).isBigO_sub.bound
  have hf : ∀ᶠ t in 𝓝 (0:ℝ), factor A (motion d X t) ≤ 1 + |L| * |t| := by
    filter_upwards [hL] with t ht
    rw [(direction d X).zero, map_one, sub_zero, Real.norm_eq_abs] at ht
    refine max_le (le_add_of_nonneg_right (by positivity)) ?_
    have ho : ‖(1 : (NativeCoordinates.standard A).Y →L[ℝ] (NativeCoordinates.standard A).Y)‖
        ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
          (fun y ↦ by rw [one_apply_eq_self,one_mul])
    have hz := (norm_sub_norm_le (matrixAction A (motion d X t)) 1).trans ht
    linarith [mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg t)]
  have ha := (((hasDerivAt_id' (0:ℝ)).const_mul |L|).const_add 1).pow n
  obtain ⟨C,hC⟩ := ha.isBigO_sub.bound
  have ht : Tendsto (fun t : ℝ ↦ |t|) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0:ℝ))
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [hf,ht.eventually hC] with t h h'
  simp only [Pi.pow_apply,mul_zero,add_zero,sub_zero,one_pow,Real.norm_eq_abs,abs_abs] at h'
  refine (pow_le_pow_left₀ (zero_le_one.trans (factor_one _)) h n).trans ?_
  have hs := (le_abs_self _).trans h'
  linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg t)]

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
