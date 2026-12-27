import CombUnipotent.Analysis.DoubleThresholdIntegral

/-!
# A Gaussian model realizing the rank-one test

BMSZ.Analysis.RankOne provides the normalized Gaussian overlap and the
cosh coefficient. The rank-one Cartan density in the symplectic variable is
sinh(2t). A separate exponential weight allows one to test any boundary.
-/

noncomputable section
namespace BMSZ.Analysis.DoubleThreshold
open Real MeasureTheory

/-- For dimensions 2 and 2m the extra oscillator contributes precisely
2m copies of the one-variable Gaussian overlap. -/
def gaussian (lam : ℝ) (m : ℕ) (x : ℝ × ℝ) : ℝ :=
  RankOne.integrand lam x.1 x.2 * (RankOne.kernel x.1 0)^m * sinh (2*x.1)

theorem gaussian_eq (lam : ℝ) (m : ℕ) (x : ℝ × ℝ) :
    gaussian lam m x =
      RankOne.integrand lam x.1 x.2 * RankOne.overlap x.1 ^ (2*m) * sinh (2*x.1) := by
  simp only [gaussian,RankOne.kernel,add_zero,sub_zero,pow_mul,sq]

theorem gaussian_continuous (lam : ℝ) (m : ℕ) : Continuous (gaussian lam m) := by
  unfold gaussian RankOne.integrand RankOne.kernel
  simp_rw [RankOne.overlap_eq]
  fun_prop (disch := intros; exact (cosh_pos _).ne')

variable {lam : ℝ} {x : ℝ × ℝ}

theorem gaussian_nonneg (lam : ℝ) (m : ℕ) (hx : x ∈ quadrant 0) :
    0 ≤ gaussian lam m x := by
  have ht : 0 ≤ x.1 := hx.1
  apply mul_nonneg (mul_nonneg (RankOne.integrand_pos _ _ _).le
    (pow_nonneg ((exp_pos _).le.trans (RankOne.kernel_bounds _ _).1) _))
  rw [Real.sinh_eq]
  exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)

private theorem factors (lam b : ℝ) (m : ℕ) (x : ℝ × ℝ) :
    exp (b*x.1) * (exp (lam*x.2) * exp (-max x.1 x.2) * exp (-x.1)^m * exp (2*x.1)) =
      kernel (1/2) (2-2*lam) (2*m-2-2*b) 2 x := by
  rw [← exp_natCast_mul,← exp_add,← exp_add,← exp_add,← exp_add,kernel]
  congr 1
  linear_combination -(min_add_max x.1 x.2)

theorem gaussian_lower (lam b : ℝ) (m : ℕ) (hx : x ∈ quadrant 1) :
    1/8 * kernel (1/2) (2-2*lam) (2*m-2-2*b) 2 x ≤ exp (b*x.1) * gaussian lam m x := by
  have ht : 1 ≤ x.1 := hx.1
  have hr : 1 ≤ x.2 := hx.2
  have ht' : 0 ≤ x.1 := by linarith
  have hr' : 0 ≤ x.2 := by linarith
  have hi : exp (lam*x.2)/2 ≤ cosh (lam*x.2) := by
    rw [cosh_eq]
    linarith [exp_pos (-(lam*x.2))]
  have hj : exp (2*x.1)/4 ≤ sinh (2*x.1) := by
    rw [Real.sinh_eq]
    linarith [Real.add_one_le_exp (2*x.1),exp_le_one_iff.mpr (by linarith : -(2*x.1) ≤ 0)]
  have hk := (RankOne.kernel_bounds x.1 x.2).1
  have hl := (RankOne.kernel_bounds x.1 0).1
  rw [abs_of_nonneg ht',abs_of_nonneg hr'] at hk
  rw [abs_of_nonneg ht',abs_zero,max_eq_left ht'] at hl
  rw [← factors]
  have hp := mul_le_mul hi hk (exp_pos _).le (cosh_pos _).le
  have hq := mul_le_mul hp (pow_le_pow_left₀ (exp_pos _).le hl m) (by positivity)
    (RankOne.integrand_pos _ _ _).le
  have hh := mul_le_mul hq hj (by positivity) (le_trans (by positivity) hq)
  exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left hh (exp_pos _).le)

theorem gaussian_upper (hlam : 0 ≤ lam) (b : ℝ) (m : ℕ) (hx : x ∈ quadrant 0) :
    exp (b*x.1) * gaussian lam m x ≤ 2^(m+1) * kernel (1/2) (2-2*lam) (2*m-2-2*b) 2 x := by
  have ht : 0 ≤ x.1 := hx.1
  have hr : 0 ≤ x.2 := hx.2
  have hi : cosh (lam*x.2) ≤ exp (lam*x.2) := by
    rw [cosh_eq]
    linarith [exp_le_exp.mpr (neg_le_self (mul_nonneg hlam hr))]
  have hj : sinh (2*x.1) ≤ exp (2*x.1) := by
    rw [Real.sinh_eq]
    linarith [exp_pos (2*x.1),exp_pos (-(2*x.1))]
  have hk := (RankOne.kernel_bounds x.1 x.2).2
  have hl := (RankOne.kernel_bounds x.1 0).2
  rw [abs_of_nonneg ht,abs_of_nonneg hr] at hk
  rw [abs_of_nonneg ht,abs_zero,max_eq_left ht] at hl
  have hn (y z : ℝ) : 0 ≤ RankOne.kernel y z := (exp_pos _).le.trans
    (RankOne.kernel_bounds y z).1
  have hp := mul_le_mul hi hk (hn _ _) (exp_pos _).le
  have hq := mul_le_mul hp (pow_le_pow_left₀ (hn _ _) hl m) (pow_nonneg (hn _ _) _) (by positivity)
  have hs : 0 ≤ sinh (2*x.1) := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)
  have hh := mul_le_mul hq hj hs (by positivity)
  rw [← factors]
  refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq ?_
  rw [mul_pow,pow_succ]
  ring

/-- The weight b is a scalar test of the t-exponent. It is independent of
the matrix coefficient of the given representation. -/
theorem weighted_gaussian_iff (hlam : 0 ≤ lam) (b : ℝ) (m : ℕ) :
    IntegrableOn (fun x ↦ exp (b*x.1) * gaussian lam m x) (quadrant 0) ↔
      lam < 1 ∧ 1 + b + lam < m := by
  have hc : Continuous (fun x ↦ exp (b*x.1) * gaussian lam m x) :=
    (continuous_const.mul continuous_fst).rexp.mul (gaussian_continuous _ _)
  refine (comparison_iff (D := 2-2*lam) (E := 2*m-2-2*b) (δ := 2) (a := 1/2)
    (R := 1) (by norm_num) zero_le_one hc.aestronglyMeasurable
    (C := (2 : ℝ)^(m+1)) (c := 1/8) (by norm_num) ?_ ?_).trans ?_
  · intro x hx
    exact (gaussian_lower lam b m hx).trans (Real.le_norm_self _)
  · intro x hx
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (gaussian_nonneg lam m hx))]
    exact gaussian_upper hlam b m hx
  · constructor
    · rintro ⟨hd,he,hs⟩
      constructor <;> linarith
    · rintro ⟨hl,hm⟩
      refine ⟨?_,?_,?_⟩ <;> linarith

/-- The actual unweighted product of Gaussian factors, the cosh coefficient
and the Cartan Jacobian. -/
theorem gaussian_iff (hlam : 0 ≤ lam) (m : ℕ) :
    IntegrableOn (gaussian lam m) (quadrant 0) ↔ lam < 1 ∧ 1 + lam < m := by
  simpa using weighted_gaussian_iff hlam 0 m

/-- At equality of the sum condition the two individual margins can both
be strictly positive while the weighted scalar kernel diverges. -/
theorem equality_diverges (hl : 0 < lam) (hu : lam < 1) (m : ℕ) :
    let b := (m : ℝ) - 1 - lam
    let D := 2 - 2*lam
    let E := 2*(m : ℝ) - 2 - 2*b
    0 < D ∧ 0 < E ∧ D+E = 2 ∧
      ¬ IntegrableOn (fun x ↦ exp (b*x.1) * gaussian lam m x) (quadrant 0) := by
  dsimp only
  rw [weighted_gaussian_iff hl.le]
  refine ⟨?_,?_,?_,fun h ↦ ?_⟩ <;> linarith

end BMSZ.Analysis.DoubleThreshold
