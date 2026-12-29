import CombUnipotent.Analysis.NativeRadial

/-! # A determinant estimate with separate row and column weights -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.PolarBound

open Matrix Finset

variable {I : Type} [Fintype I] [DecidableEq I]

theorem det_weighted (M : Matrix I I ℂ) (r s : I → ℝ) {c : ℝ}
    (h : ∀ i j, ‖M i j‖ ≤ c * r i * s j) :
    ‖M.det‖ ≤ Fintype.card (Equiv.Perm I) * c ^ Fintype.card I *
      (∏ i, r i) * ∏ j, s j := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  have hu (σ : Equiv.Perm I) : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
  calc
    _ ≤ ∑ _σ : Equiv.Perm I, c ^ Fintype.card I * (∏ i, r i) * ∏ j, s j := by
      refine sum_le_sum fun σ _ ↦ ?_
      rw [norm_mul, hu, one_mul, norm_prod]
      apply (prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ h (σ i) i)).trans_eq
      rw [prod_mul_distrib, prod_mul_distrib, Equiv.prod_comp σ r, prod_const, card_univ]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

def diag (a : I → ℝ) := Matrix.diagonal (fun i ↦ (a i : ℂ))

def volume (a : I → ℝ) := ∏ i, max 1 (a i)

omit [DecidableEq I] in
theorem volume_pos (a : I → ℝ) : 0 < volume a :=
  prod_pos (fun _ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem volume_le {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) :
    volume a ≤ ‖(1 + diag a).det‖ := by
  rw [diag, ← diagonal_one, diagonal_add, det_diagonal, norm_prod]
  apply prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (le_max_left _ _))
  intro i _
  change max 1 (a i) ≤ ‖(1 : ℂ) + (a i : ℂ)‖
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg zero_le_one (ha i))]
  exact max_le (le_add_of_nonneg_right (ha i)) (le_add_of_nonneg_left zero_le_one)

theorem det_middle {a b : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {K L : Matrix I I ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hk : ∀ i j, ‖K i j‖ ≤ c) (hl : ∀ i j, ‖L i j‖ ≤ c) :
    ‖(K + diag a * L * diag b).det‖ ≤ Fintype.card (Equiv.Perm I) *
      (2*c)^Fintype.card I * volume a * volume b := by
  apply det_weighted
  intro i j
  rw [Matrix.add_apply, diag, diag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (ha i), abs_of_nonneg (hb j)]
  have hi := le_max_left (1:ℝ) (a i)
  have hj := le_max_left (1:ℝ) (b j)
  have h₁ : ‖K i j‖ ≤ c * max 1 (a i) * max 1 (b j) := by
    apply (hk i j).trans
    exact (le_mul_of_one_le_right hc hi).trans (le_mul_of_one_le_right (by positivity) hj)
  have h₂ : a i * ‖L i j‖ * b j ≤ c * max 1 (a i) * max 1 (b j) := by
    rw [mul_comm (a i)]
    exact mul_le_mul (mul_le_mul (hl i j) (le_max_right _ _) (ha i) hc)
      (le_max_right _ _) (hb j) (by positivity)
  linarith

end BMSZ.Analysis.SectionTen.PolarBound
