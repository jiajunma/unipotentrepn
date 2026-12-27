import CombUnipotent.Analysis.HeisenbergDilation

/-! # Growth of the full Schwartz space under positive dilations -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg Topology

namespace RadialGrowth
open scoped NNReal


open Real Finset
variable {l : ℕ} {w : Coord l}

theorem dilation_norm (h : ∀ i, 0 ≤ w i) :
    ‖(coordEquiv w).toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖exp (-w i) * x i‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (h i)))).trans
    (norm_le_pi_norm x i)

theorem position (h : ∀ i, 0 ≤ w i) (x : Coord l) :
    ‖x‖ ≤ exp (∑ i, w i) * ‖coordEquiv w x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hi := single_le_sum (f := w) (fun j _ ↦ h j) (mem_univ i)
  calc
    ‖x i‖ = exp (w i) * ‖exp (-w i) * x i‖ := by
      rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le,← mul_assoc,← exp_add]
      simp
    _ ≤ _ := mul_le_mul (exp_le_exp.mpr hi) (norm_le_pi_norm (coordEquiv w x) i)
      (norm_nonneg _) (exp_pos _).le

theorem scale_bound (h : ∀ i, 0 ≤ w i) (k n : ℕ) (u : Model l) :
    SchwartzMap.seminorm ℂ k n (scale w u) ≤
      exp (∑ i, w i) ^ k * SchwartzMap.seminorm ℂ k n u := by
  have h₀ : ‖factor w‖ ≤ 1 := by
    rw [factor,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sum_nonneg fun i _ ↦ h i))
      (by norm_num)
  change SchwartzMap.seminorm ℂ k n
    (factor w • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (coordEquiv w) u) ≤ _
  rw [map_smul_eq_mul]
  refine (mul_le_of_le_one_left (apply_nonneg _ _) h₀).trans ?_
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (mul_nonneg (by positivity) (apply_nonneg _ _))
  intro x
  let L := (coordEquiv w).toContinuousLinearMap
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (u.smooth n) x le_rfl]
  have hp : ∏ _i : Fin n, ‖L‖ ≤ 1 := by
    rw [prod_const]
    exact pow_le_one₀ (norm_nonneg _) (dilation_norm h)
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (position h x) k)
    ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hp)) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (u.le_seminorm ℂ k n (L x)) (by positivity)

end RadialGrowth
end BMSZ.Analysis.Symplectic
