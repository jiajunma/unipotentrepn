import CombUnipotent.Analysis.Consequences
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomial functions in Construction Lemma 6.4 and Definition 6.5

We keep the Cartan embedding linear. A polynomial function on the full
tangent space then restricts to an actual polynomial on the split Cartan,
bounded by a power of one plus the invariant quadratic polynomial.
-/

noncomputable section
namespace BMSZ.Analysis.RadialPolynomial
open MvPolynomial

variable {n : ℕ} {σ : Type*} {c μ : ℝ} {Ξ F : Coord n → ℝ}

/-- Pull a polynomial back along a linear Cartan embedding. -/
def pull (L : Coord n →ₗ[ℝ] (σ → ℝ)) (P : MvPolynomial σ ℝ) :
    MvPolynomial (Fin n) ℝ :=
  eval₂ C (fun j ↦ ∑ i : Fin n, X i * C (L (fun k ↦ if i = k then 1 else 0) j)) P

theorem eval_pull (L : Coord n →ₗ[ℝ] (σ → ℝ)) (P : MvPolynomial σ ℝ) (t : Coord n) :
    eval t (pull L P) = eval (L t) P := by
  rw [pull, ← eval_assoc]
  apply congrArg (fun y ↦ eval y P)
  funext j
  rw [LinearMap.pi_apply_eq_sum_univ L t]
  simp [Finset.sum_apply]

theorem continuous_eval (P : MvPolynomial (Fin n) ℝ) :
    Continuous fun t : Coord n ↦ eval t P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact continuous_const
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP => simp only [map_mul,eval_X]; exact hP.mul (continuous_apply i)

/-- An unsigned polynomial bound also covers arbitrary signed polynomials. -/
theorem eval_bound (P : MvPolynomial (Fin n) ℝ) :
    ∃ (A : ℝ) (k : ℕ), 0 < A ∧ ∀ t : Coord n, |eval t P| ≤ A * poly k t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|a| + 1, 0, by positivity, fun t ↦ ?_⟩
    simp [poly]
  | add P Q hP hQ =>
    obtain ⟨A,k,hA,hP⟩ := hP
    obtain ⟨B,l,hB,hQ⟩ := hQ
    refine ⟨A+B, k+l, add_pos hA hB, fun t ↦ ?_⟩
    have ht : 1 ≤ 1 + mass t := le_add_of_nonneg_right (mass_nonneg _)
    rw [map_add,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((hP t).trans ?_) ((hQ t).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega : k ≤ k+l)) hA.le
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega : l ≤ k+l)) hB.le
  | mul_X P i hP =>
    obtain ⟨A,k,hA,hP⟩ := hP
    refine ⟨A, k+1, hA, fun t ↦ ?_⟩
    rw [map_mul,abs_mul,eval_X,poly,pow_succ,← mul_assoc]
    exact mul_le_mul (hP t) ((coord_le_mass t i).trans (le_add_of_nonneg_left zero_le_one))
      (abs_nonneg _) (mul_nonneg hA.le (poly_nonneg k t))

theorem invariant_bound (P : MvPolynomial (Fin n) ℝ) :
    ∃ (A : ℝ) (k : ℕ), 0 < A ∧ ∀ t : Coord n, |eval t P| ≤ A * invariantPoly k t := by
  obtain ⟨A,k,hA,h⟩ := eval_bound P
  refine ⟨A * (1 + (n : ℝ))^k,k,by positivity,fun t ↦ ?_⟩
  rw [mul_assoc]
  exact (h t).trans (mul_le_mul_of_nonneg_left (poly_le_invariant k t) hA.le)

/-- Definition 6.5 with a genuine positive multivariate polynomial witness. -/
theorem isBounded_iff_polynomial (hΞ : ∀ t, 0 ≤ Ξ t) :
    IsBounded c μ Ξ F ↔
      ∃ P : MvPolynomial (Fin n) ℝ, (∀ t, 0 < eval t P) ∧
        ∀ t, F t ≤ eval t P * psi c t ^ μ * Ξ t := by
  constructor
  · rintro ⟨A,k,hA,h⟩
    let P : MvPolynomial (Fin n) ℝ := C A * (1 + ∑ i : Fin n, X i ^ 2)^k
    have he (t : Coord n) : eval t P = A * invariantPoly k t := by
      simp [P,invariantPoly]
    exact ⟨P, fun t ↦ (he t).symm ▸ mul_pos hA (invariantPoly_pos k t),
      fun t ↦ (he t).symm ▸ h t⟩
  · rintro ⟨P,_,h⟩
    obtain ⟨A,k,hA,hP⟩ := invariant_bound P
    exact ⟨A,k,hA,fun t ↦ (h t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hP t))
        (Real.rpow_pos_of_pos (psi_pos _ _) _).le) (hΞ t))⟩

/-- Lemma 6.3 needs no nonnegativity assumption on the parameter. -/
theorem lemma_6_3 {ν b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (H : HC (c/2) b ν Ξ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t, psi c t ^ ν ≤ A * Ξ t := by
  refine ⟨psiConst n c ν * H.C, mul_pos (Real.exp_pos _) H.hC, fun t ↦ ?_⟩
  rw [mul_assoc]
  refine (psi_comparison hc ν t).1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine (Real.exp_le_exp.mpr ?_).trans (H.lower t)
  unfold rho
  linarith [mul_nonneg hb (moment_nonneg t)]

/-- Each nonzero Cartan coordinate accounts for two opposite weight spaces
of multiplicity c. The rank bound therefore forces rank zero when ν is negative. -/
theorem rank_zero_of_negative_nu (s : Kind) {N : ℝ}
    (hr : 2*s.mult*(n : ℝ) ≤ N) (hn : s.nu N < 0) : n = 0 := by
  by_contra h
  have hu : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  cases s <;> norm_num [Kind.nu,Kind.mult] at hn hr <;> linarith

theorem rank_zero_psi (c ν : ℝ) (t : Coord 0) : psi c t ^ ν = 1 := by
  simp [psi]

end BMSZ.Analysis.RadialPolynomial
