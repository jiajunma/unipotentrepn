import CombUnipotent.Analysis.NativeRallisDilationGain

/-! # Balancing a real exponent by an even determinant power -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical


variable {C s r x : ℝ} {m : ℕ}

theorem even_degree (s : ℝ) : ∃ N : ℕ, s+1 ≤ ((2*N : ℕ) : ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_ge (s+1)
  exact ⟨N,hN.trans (Nat.cast_le.mpr (by omega))⟩

theorem power_bound (hc : 1 ≤ C) (hm : s ≤ (m:ℝ))
    (hr : 0 < r) (h : 1 ≤ C*r) (hx : 0 ≤ x) (hy : r*x ≤ C) :
    r^s * x^m ≤ (C*C)^m / C^s := by
  have hc' : 0 < C := by linarith
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hc' _)).mpr
  calc r^s * x^m * C^s
    _ = (C*r)^s * x^m := by rw [Real.mul_rpow hc'.le hr.le]; ring
    _ ≤ (C*r)^m * x^m := by
      rw [← Real.rpow_natCast (C*r)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h hm) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow,mul_assoc]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hy hc'.le) _

theorem two_powers (hc : 1 ≤ C) (hm : s+1 ≤ (m:ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r x : ℝ), 0 < r → 1 ≤ C*r → 0 ≤ x → r*x ≤ C →
      r^s * x^m ≤ B ∧ r^s * x^m * r ≤ B := by
  have hc' : 0 < C := by linarith
  refine ⟨max ((C*C)^m/C^s) ((C*C)^m/C^(s+1)), by positivity, fun r x hr h hx hy ↦ ?_⟩
  have h₁ := power_bound (s := s) (m := m) hc (by linarith) hr h hx hy
  have h₂ := power_bound hc hm hr h hx hy
  rw [Real.rpow_add_one hr.ne',mul_right_comm] at h₂
  exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_right _ _)⟩

theorem power_lower (hc : 1 ≤ C) (s : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 0 < r → 1 ≤ C*r → r ≤ 2*C → a ≤ r^s := by
  have hc' : 0 < C := by linarith
  refine ⟨min ((C⁻¹)^s) ((2*C)^s),by positivity,fun r hr h h' ↦ ?_⟩
  rcases le_total 0 s with hs|hs
  · have hr' : C⁻¹ ≤ r := (inv_le_iff_one_le_mul₀ hc').mpr ((mul_comm C r) ▸ h)
    exact (min_le_left _ _).trans (Real.rpow_le_rpow (by positivity) hr' hs)
  exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hr h' hs)

end BMSZ.Analysis.StarExact.Dilation
