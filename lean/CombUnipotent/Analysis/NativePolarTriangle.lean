import CombUnipotent.Analysis.NativeDetBound

/-! # Growth of the positive diagonal volume under multiplication -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.PolarBound

open Matrix Finset

variable {G I : Type} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
  {K : Subgroup G} [CompactSpace K] (ρ : G →* Matrix I I ℂ)
  (hc : Continuous ρ) (d : G → I → ℝ)
  (hd : ∀ g i, 0 ≤ d g i)
  (hk : ∀ g, ∃ k l : K, ρ g = ρ k * diag (d g) * ρ l)

include hc in
theorem entries : ∃ c : ℝ, 1 ≤ c ∧ ∀ k : K, ∀ i j, ‖ρ k i j‖ ≤ c := by
  let F (k : K) (i j : I) := ρ k i j
  have h : Continuous F :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (hc.matrix_elem i j).comp continuous_subtypeVal
  obtain ⟨c, h⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  refine ⟨max 1 c, le_max_left _ _, fun k i j ↦ ?_⟩
  exact (norm_le_pi_norm (F k i) j).trans ((norm_le_pi_norm (F k) i).trans
    ((h k (Set.mem_univ _)).trans (le_max_right _ _)))

omit [TopologicalSpace G] [CompactSpace K] in
theorem change_frames (a b c : I → ℝ) (k l u v p q : K)
    (h : ρ p * diag c * ρ q = ρ k * diag a * ρ l * (ρ u * diag b * ρ v)) :
    1 + diag c = ρ (↑(p⁻¹*k) : G) *
      (ρ (↑(k⁻¹*p*q*v⁻¹) : G) + diag a * ρ (↑(l*u) : G) * diag b) * ρ (↑(v*q⁻¹) : G) := by
  have e := congrArg (fun M ↦ ρ (p.val⁻¹) * M * ρ (q.val⁻¹)) h
  have left (x : G) (T : Matrix I I ℂ) : ρ x⁻¹ * (ρ x * T) = T := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have right (x : G) (T : Matrix I I ℂ) : ρ x * (ρ x⁻¹ * T) = T := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have cancel (x : G) : ρ x * ρ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  simp only [mul_assoc, cancel, mul_one, left] at e
  simp only [mul_add, add_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, mul_assoc,
    left, right, cancel]
  rw [e]

include hc hd hk in
theorem volume_mul :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g h, volume (d (g*h)) ≤ C * volume (d g) * volume (d h) := by
  obtain ⟨c, hc', he⟩ := entries (K := K) ρ hc
  have hc₀ : 0 ≤ c := zero_le_one.trans hc'
  let n : ℝ := Fintype.card (Equiv.Perm I)
  let C := n * c^Fintype.card I
  have hC (k : K) : ‖(ρ k).det‖ ≤ C := by
    simpa [n, C] using det_weighted (ρ k) (fun _ ↦ 1) (fun _ ↦ 1) (c := c)
      (fun i j ↦ by simpa using he k i j)
  refine ⟨max 1 (C * (n * (2*c)^Fintype.card I) * C), le_max_left _ _, fun g h ↦ ?_⟩
  obtain ⟨k, l, eg⟩ := hk g
  obtain ⟨u, v, eh⟩ := hk h
  obtain ⟨p, q, ep⟩ := hk (g*h)
  rw [map_mul, eg, eh] at ep
  apply (volume_le (hd _)).trans
  rw [change_frames ρ _ _ _ k l u v p q ep.symm, det_mul, det_mul, norm_mul, norm_mul]
  have mid := det_middle (hd g) (hd h) hc₀ (he (k⁻¹*p*q*v⁻¹)) (he (l*u))
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  apply (mul_le_mul (mul_le_mul (hC _) mid (norm_nonneg _) hC₀) (hC _)
    (norm_nonneg _) (mul_nonneg hC₀ ((norm_nonneg _).trans mid))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (volume_pos _).le) (volume_pos _).le)
  unfold n
  exact le_of_eq (by ring)

end BMSZ.Analysis.SectionTen.PolarBound
