import CombUnipotent.Analysis.Vacuum

/-! # The exact Gaussian matrix coefficient for arbitrary real dilations -/

noncomputable section
namespace BMSZ.Analysis.Vacuum
open Real Finset MeasureTheory RankOne
variable {l : ℕ}

def atom (t x : ℝ) :=
  exp (-t / 2) / √π * (exp (-(exp (-t) * x) ^ 2 / 2) * exp (-x ^ 2 / 2))

theorem integral_atom (t : ℝ) : (∫ x, atom t x) = overlap t := by
  unfold atom overlap
  rw [integral_const_mul]

theorem normal_sq (l : ℕ) : normal l * normal l = (√π ^ l)⁻¹ := by
  rw [normal, ← mul_pow, ← sq, inv_pow, sq_sqrt (sqrt_nonneg _), inv_pow]

theorem factorization (w x : Coord l) (z : ℂ) :
    schrodinger w z (vector l) (vector l) x = z * ((∏ i, atom (w i) (x i) : ℝ) : ℂ) := by
  have hr : (∏ i, atom (w i) (x i)) =
      exp (-(∑ i, w i) / 2) *
      (normal l * exp (exponent (dilate w x))) * (normal l * exp (exponent x)) := by
    simp only [atom, prod_mul_distrib, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
      ← exp_sum, ← sum_div, sum_neg_distrib, exponent, dilate]
    rw [div_eq_mul_inv _ (√π ^ l), ← normal_sq]
    ring
  rw [schrodinger, vector_apply, vector_apply, ← starRingEnd_apply, Complex.conj_ofReal, hr]
  simp only [Complex.ofReal_mul, mul_assoc]

theorem gaussian_integral (w : Coord l) (z : ℂ) :
    (∫ x, schrodinger w z (vector l) (vector l) x) =
      z * ((∏ i, overlap (w i) : ℝ) : ℂ) := by
  simp_rw [factorization]
  rw [integral_const_mul, integral_complex_ofReal,
    integral_fintype_prod_volume_eq_prod (E := fun _ : Fin l ↦ ℝ) (fun i ↦ atom (w i))]
  simp only [integral_atom]

theorem overlap_pos (t : ℝ) : 0 < overlap t := by rw [overlap_eq]; positivity

theorem gaussian_abs (w : Coord l) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∫ x, schrodinger w z (vector l) (vector l) x‖ = ∏ i, overlap (w i) := by
  rw [gaussian_integral, norm_mul, hz, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (prod_nonneg fun _ _ ↦ (overlap_pos _).le)]

@[simp] theorem overlap_zero : overlap 0 = 1 := by simp [overlap_eq]

theorem unit_vector (l : ℕ) :
    (∫ x, vector l x * star (vector l x)) = 1 := by
  have h := gaussian_integral (0 : Coord l) 1
  simpa [schrodinger, show dilate (0 : Coord l) = id from funext fun x ↦
    funext fun i ↦ by simp [dilate]] using h

end BMSZ.Analysis.Vacuum
