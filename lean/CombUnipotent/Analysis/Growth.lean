import CombUnipotent.Analysis.Parameters

/-!
# Comparison with Definition 6.5

We keep the two Harish-Chandra estimates explicit. On the Cartan chamber we use
the invariant polynomial (1 + ∑ tᵢ²)^k, the restriction of a polynomial in
the trace of the square. Estimates off the chamber use a majorant, never a
claim about the ordering of coordinates there.
-/

noncomputable section
namespace BMSZ.Analysis
open Real Finset

variable {n : ℕ}

/-- The factor in Definition 6.5 after pairing opposite eigenvalues of exp H. -/
def psi (c : ℝ) (t : Coord n) := ∏ i, cosh (t i / 2) ^ (-c)

theorem psi_pos (c : ℝ) (t : Coord n) : 0 < psi c t :=
  prod_pos fun _ _ ↦ rpow_pos_of_pos (cosh_pos _) _

theorem log_cosh_bounds (x : ℝ) :
    |x| - log 2 ≤ log (cosh x) ∧ log (cosh x) ≤ |x| := by
  rw [← cosh_abs, le_log_iff_exp_le (cosh_pos _), log_le_iff_le_exp (cosh_pos _),
    exp_sub, exp_log (by norm_num : (0 : ℝ) < 2), cosh_eq]
  have h := exp_le_exp.mpr (neg_le_self (abs_nonneg x))
  constructor <;> linarith [exp_pos (-|x|)]

theorem log_psi (c : ℝ) (t : Coord n) :
    log (psi c t) = -c * ∑ i, log (cosh (t i / 2)) := by
  apply exp_injective
  rw [exp_log (psi_pos _ _), mul_sum, exp_sum, psi]
  exact prod_congr rfl fun i _ ↦ by rw [Real.rpow_def_of_pos (cosh_pos _), mul_comm]

theorem log_psi_bounds {c : ℝ} (hc : 0 ≤ c) (t : Coord n) :
    0 ≤ log (psi c t) + c / 2 * mass t ∧
    log (psi c t) + c / 2 * mass t ≤ c * n * log 2 := by
  have h (i : Fin n) := log_cosh_bounds (t i / 2)
  simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  have hl := sum_le_sum (s := univ) fun i _ ↦ (h i).1
  have hu := sum_le_sum (s := univ) fun i _ ↦ (h i).2
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_div] at hl hu
  rw [log_psi, mass]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl hc, mul_le_mul_of_nonneg_left hu hc]

/-- The exponent μ in the definition may have either sign. -/
def psiConst (n : ℕ) (c μ : ℝ) := exp (|μ| * (c * n * log 2))

theorem psi_comparison {c : ℝ} (hc : 0 ≤ c) (μ : ℝ) (t : Coord n) :
    psi c t ^ μ ≤ psiConst n c μ * exp (-(c / 2) * μ * mass t) ∧
    exp (-(c / 2) * μ * mass t) ≤ psiConst n c μ * psi c t ^ μ := by
  obtain ⟨h₁, h₂⟩ := log_psi_bounds hc t
  have h := mul_le_mul_of_nonneg_left h₂ (abs_nonneg μ)
  have h₃ := mul_le_mul_of_nonneg_right (le_abs_self μ) h₁
  have h₄ := mul_le_mul_of_nonneg_right (neg_le_abs μ) h₁
  rw [Real.rpow_def_of_pos (psi_pos c t), psiConst, ← exp_add, ← exp_add,
    exp_le_exp, exp_le_exp]
  constructor <;> linarith

def invariantPoly (k : ℕ) (t : Coord n) := (1 + ∑ i, t i ^ 2) ^ k

theorem invariantPoly_pos (k : ℕ) (t : Coord n) : 0 < invariantPoly k t := by
  unfold invariantPoly
  positivity

theorem invariantPoly_le (k : ℕ) (t : Coord n) : invariantPoly k t ≤ poly (2 * k) t := by
  have h := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun i ↦ |t i|)
    (fun i _ ↦ abs_nonneg (t i))
  simp only [sq_abs] at h
  change ∑ i, t i ^ 2 ≤ mass t ^ 2 at h
  rw [invariantPoly, poly, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [mass_nonneg t]) _

theorem poly_le_invariant (k : ℕ) (t : Coord n) :
    poly k t ≤ (1 + (n : ℝ)) ^ k * invariantPoly k t := by
  have h : mass t ≤ ∑ i, (1 + t i ^ 2) := by
    refine sum_le_sum fun i _ ↦ ?_
    nlinarith [sq_abs (t i), sq_nonneg (|t i| - 1)]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  rw [poly, invariantPoly, ← mul_pow]
  apply pow_le_pow_left₀ (by linarith [mass_nonneg t])
  nlinarith [show 0 ≤ (n : ℝ) * ∑ i, t i ^ 2 by positivity]

/-- The Harish-Chandra input. Outside the chamber we may set Ξ = exp(-ρ). -/
structure HC (a b ν : ℝ) (Ξ : Coord n → ℝ) where
  pos : ∀ t, 0 < Ξ t
  C : ℝ
  hC : 0 < C
  k : ℕ
  upper : ∀ t, Ξ t ≤ C * poly k t * exp (-rho a b ν t)
  lower : ∀ t, exp (-rho a b ν t) ≤ C * Ξ t

/-- A coefficient or an absolute integral with the growth of Definition 6.5.
Factors coming from the vectors can be kept separate via a normalized bound. -/
def IsBounded (c μ : ℝ) (Ξ F : Coord n → ℝ) :=
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ t, F t ≤ C * invariantPoly k t * psi c t ^ μ * Ξ t

def ExpBound (u F : Coord n → ℝ) :=
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ t, F t ≤ C * poly k t * exp (u t)

theorem isBounded_iff {c b ν μ : ℝ} {Ξ F : Coord n → ℝ}
    (hc : 0 ≤ c) (H : HC (c / 2) b ν Ξ) :
    IsBounded c μ Ξ F ↔ ExpBound (growth (c / 2) b ν μ) F := by
  have h0 : 0 < psiConst n c μ := exp_pos _
  have h1 (t : Coord n) : 0 < psi c t ^ μ := rpow_pos_of_pos (psi_pos _ _) _
  constructor
  · rintro ⟨C, k, hp, h⟩
    refine ⟨C * psiConst n c μ * H.C, 2 * k + H.k,
      mul_pos (mul_pos hp h0) H.hC, fun t ↦ (h t).trans ?_⟩
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (invariantPoly_le k t) hp.le)
      (psi_comparison hc μ t).1 (h1 t).le (mul_nonneg hp.le (poly_nonneg _ _)))
      (H.upper t) (H.pos t).le (by have := poly_nonneg (2 * k) t; positivity)).trans_eq ?_
    rw [growth, sub_eq_add_neg, exp_add]
    simp only [poly, pow_add]
    ring
  · rintro ⟨C, k, hp, h⟩
    refine ⟨C * (1 + (n : ℝ)) ^ k * psiConst n c μ * H.C, k,
      mul_pos (by positivity) H.hC, fun t ↦ (h t).trans ?_⟩
    rw [growth, sub_eq_add_neg, exp_add, ← mul_assoc]
    have hi := invariantPoly_pos k t
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (poly_le_invariant k t) hp.le)
      (psi_comparison hc μ t).2 (exp_pos _).le (by positivity))
      (H.lower t) (exp_pos _).le (by have := h1 t; positivity)).trans_eq ?_
    ring

end BMSZ.Analysis
