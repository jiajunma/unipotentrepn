import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzContains

/-! # Polynomial growth of the normalized inducing character -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing

variable {H S D R : Type*} [Group H] [Group S]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  {B : H →* (D →L[ℝ] D)} {η : S →* H}
  {M : S →* (R →L[ℝ] R)}


theorem det_bound (P : (D →L[ℝ] D) →L[ℝ] (R →L[ℝ] R))
    (h : ∀ s, M s = P (B (η s))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s, |(M s).det| ≤ C * size B (η s) ^ Module.finrank ℝ R := by
  have hd : Continuous (fun a ↦ |(P a).det|) :=
    (ContinuousLinearMap.continuous_det.comp P.continuous).abs
  obtain ⟨C,hC⟩ := ((isCompact_closedBall 0 1).image hd).bddAbove
  refine ⟨max 1 C,le_max_left ..,fun s ↦ ?_⟩
  let t := size B (η s)
  have ht : 0 < t := size_pos _ _
  have hu : t⁻¹ • B (η s) ∈ closedBall 0 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg ht.le,
      inv_mul_le_iff₀ ht,mul_one]
    exact norm_le B _
  have he : |(P (t⁻¹ • B (η s))).det| ≤ max 1 C :=
    (hC (Set.mem_image_of_mem _ hu)).trans (le_max_right ..)
  rw [map_smul,← h] at he
  change |LinearMap.det (t⁻¹ • (M s).toLinearMap)| ≤ _ at he
  rw [LinearMap.det_smul,abs_mul,abs_pow,abs_inv,abs_of_pos ht,inv_pow,
    inv_mul_le_iff₀ (pow_pos ht _),mul_comm] at he
  exact he

theorem det_inverse (M : S →* (R →L[ℝ] R)) (s : S) :
    |(M s).det|⁻¹ = |(M s⁻¹).det| := by
  apply inv_eq_of_mul_eq_one_right
  rw [← abs_mul]
  have h : (M s).toLinearMap * (M s⁻¹).toLinearMap = 1 := by
    change (M s * M s⁻¹).toLinearMap = _
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  change |LinearMap.det (M s).toLinearMap * LinearMap.det (M s⁻¹).toLinearMap| = _
  rw [← map_mul,h,map_one,abs_one]

theorem polynomial_det {θ : S → ℂ}
    (P : (D →L[ℝ] D) →L[ℝ] (R →L[ℝ] R))
    (h : ∀ s, M s = P (B (η s))) (a : ℝ) (ha : ∀ s, ‖θ s‖ = |(M s).det| ^ a) :
    Polynomial B η θ := by
  obtain ⟨C,hC,hb⟩ := det_bound P h
  obtain ⟨n,hn⟩ := exists_nat_gt |a|
  let d := Module.finrank ℝ R
  have hc : 0 < C := zero_lt_one.trans_le hC
  refine ⟨d*n,C^n,by positivity,fun s ↦ ?_⟩
  have hv : 1 ≤ C * size B (η s)^d := one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ (size_one B _))
  rw [ha,pow_mul,← mul_pow,← Real.rpow_natCast]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hv hn.le)
  rcases le_total 0 a with hp | hp
  · rw [abs_of_nonneg hp]
    exact Real.rpow_le_rpow (abs_nonneg _) (hb _) hp
  · have hi := hb s⁻¹
    rw [map_inv η,size_inv,← det_inverse] at hi
    rw [abs_of_nonpos hp,show |(M s).det| ^ a = (|(M s).det|⁻¹) ^ (-a) by
      rw [Real.inv_rpow (abs_nonneg _),Real.rpow_neg (abs_nonneg _),inv_inv]]
    exact Real.rpow_le_rpow (by positivity) hi (neg_nonneg.mpr hp)

end Packing
end BMSZ.Analysis.OpenCell.Induction
