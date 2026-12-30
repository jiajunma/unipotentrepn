import CombUnipotent.Theory.JAMSDecayBounds

/-! # Relative bounds under translation on signed exponential lines -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Analysis
open BMSZ.Theory.Paper.JAMS BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant
open BMSZ.Analysis.OpenCell.Induction Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator ComplexConjugate

theorem inverse_relative {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (h : |a-b| ≤ u*a) :
    |a⁻¹ - b⁻¹| ≤ u * b⁻¹ := by
  have he : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by
    field_simp [ha.ne', hb.ne'] <;> ring
  rw [he, abs_div, abs_sub_comm, abs_of_pos (mul_pos ha hb),
    div_le_iff₀ (mul_pos ha hb)]
  apply h.trans_eq
  field_simp [hb.ne'] <;> ring

theorem inverse_relative_twice {a b u : ℝ} (hb : 0 ≤ b) (hu : u ≤ 1) (h : |a-b| ≤ u*b) :
    a ≤ 2*b := by
  linarith [(abs_le.mp h).2, mul_le_of_le_one_left hb hu]

theorem inverse_size_single_power {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (B : H →* (D →L[ℝ] D)) (m : ℕ) (x : H) :
    inverseSize B 1 x ^ m = inverseSize B m x := by
  simp only [inverseSize, pow_one, inv_pow]

theorem power_relative_step {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha2 : a ≤ 2*b) (m : ℕ) (h :
    |a-b| ≤ u*b) (hm : |a^m-b^m| ≤ v*b^m) :
    |a^(m+1) - b^(m+1)| ≤ (2*v+u)*b^(m+1) := by
  have he : a ^ (m + 1) - b ^ (m + 1) =
      (a ^ m - b ^ m) * a + b ^ m * (a - b) := by
    rw [pow_succ a m, pow_succ b m]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha,
    abs_of_nonneg (pow_nonneg hb m)]
  have t := (mul_le_mul_of_nonneg_left ha2 (abs_nonneg (a ^ m - b ^ m))).trans
    (mul_le_mul_of_nonneg_right hm
      (show (0 : ℝ) ≤ 2 * b from mul_nonneg (by norm_num) hb))
  exact (add_le_add t (mul_le_mul_of_nonneg_left h (pow_nonneg hb m))).trans_eq (by
    rw [pow_succ b m]
    ring)

theorem relative_common_bound {ι : Type} [Fintype ι] (C : ι → ℝ) (hc : ∀ i, 0 ≤ C i) (i : ι) (t x :
    ℝ) (hx : 0 ≤ x) :
    C i * |t| * x ≤ (∑ j, C j) * |t| * x := by
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := C) (fun k _ ↦ hc k) (Finset.mem_univ i))
      (abs_nonneg t)) hx

theorem relative_small_time (C : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), C * |t| ≤ 1 := by
  have hc : Continuous (fun t : ℝ ↦ C * |t|) :=
    continuous_const.mul continuous_id.abs
  exact (hc.continuousAt.eventually
    (gt_mem_nhds (show C * |(0 : ℝ)| < 1 by simp))).mono
    fun _ hx ↦ le_of_lt hx

theorem signed_exponential_bound (g : GroupLabel) (A : Signature.Sq g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ‖(Family.realUnitExp (t • A)).val - 1‖ ≤ C * |t| := by
  obtain ⟨c, hc⟩ := (Family.real_exp_deriv A).isBigO_sub.bound
  refine ⟨|c|, abs_nonneg _, ?_⟩
  filter_upwards [hc] with t ht
  simpa only [zero_smul, Family.real_exp_zero, Units.val_one, sub_zero, Real.norm_eq_abs] using
    ht.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _))

theorem size_both_times {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B : H →*
    (D →L[ℝ] D)) (h : ℝ → H) (C : ℝ) (hf : ∀ᶠ t in 𝓝 (0 : ℝ), ‖B (h t) - 1‖ ≤ C * |t|) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ‖B (h t) - 1‖ ≤ C * |t| ∧ ‖B (h (-t)) - 1‖ ≤ C * |t| := by
  have hn : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ))
  filter_upwards [hf, hn.eventually hf] with t ht hneg
  exact ⟨ht, by simpa only [abs_neg] using hneg⟩

theorem size_reverse_relative {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B :
    H →* (D →L[ℝ] D)) (h x : H) {u : ℝ} (hs : ∀ y, |Packing.size B (h⁻¹*y) - Packing.size B y| ≤ u
    * Packing.size B y) :
    |Packing.size B (h*x) - Packing.size B x| ≤ u * Packing.size B (h*x) := by
  have hh := hs (h * x)
  rw [inv_mul_cancel_left, abs_sub_comm] at hh
  exact hh

theorem size_translate_forward {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B :
    H →* (D →L[ℝ] D)) (h x : H) (u : ℝ) (hu : 0 ≤ u) (hf : ‖B h - 1‖ ≤ u) :
    ‖B (h*x) - B x‖ ≤ u * Packing.size B x := by
  have e : B (h * x) - B x = (B h - 1) * B x := by
    rw [map_mul, sub_mul, one_mul]
  rw [e]
  exact (norm_mul_le _ _).trans
    (mul_le_mul hf (Packing.norm_le B x) (norm_nonneg _) hu)

theorem size_translate_inverse {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B :
    H →* (D →L[ℝ] D)) (h x : H) (u : ℝ) (hu : 0 ≤ u) (hi : ‖B h⁻¹ - 1‖ ≤ u) :
    ‖B (h*x)⁻¹ - B x⁻¹‖ ≤ u * Packing.size B x := by
  have e : B (h*x)⁻¹ - B x⁻¹ = B x⁻¹ * (B h⁻¹ - 1) := by
    rw [mul_inv_rev, map_mul, mul_sub, mul_one]
  have hn := Packing.norm_le B x⁻¹
  rw [Packing.size_inv] at hn
  rw [e, mul_comm u]
  apply (norm_mul_le _ _).trans (mul_le_mul hn hi (norm_nonneg _) (Packing.size_pos B x).le)

theorem size_translate_pair {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B : H
    →* (D →L[ℝ] D)) (h x : H) (u : ℝ) (hf : ‖B (h*x) - B x‖ ≤ u * Packing.size B x) (hi : ‖B
    (h*x)⁻¹ - B x⁻¹‖ ≤ u * Packing.size B x) :
    |Packing.size B (h*x) - Packing.size B x| ≤ u * Packing.size B x := by
  apply (size_graph_difference B (h*x) x).trans
  rw [Prod.norm_def]
  exact max_le hf hi

end BMSZ.Theory.Paper.JAMS
