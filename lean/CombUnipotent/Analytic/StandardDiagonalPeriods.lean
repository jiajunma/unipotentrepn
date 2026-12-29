import CombUnipotent.Analytic.MatrixGeneration
import CombUnipotent.Analytic.MatrixPhases

/-! # Scalar phases and adjoint periods for the standard matrix grading -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_adjoint_period_entries {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (x : Matrix ι ι ℂ) :
    unitAdj (Matrix ι ι ℂ) (unitExp ((π * Complex.I : ℂ) • Matrix.diagonal d)) x = x ↔ ∀ i j, x i j ≠ 0 → ∃ k : ℤ, d i - d j = 2 * (k : ℂ) := by
  have h : ∀ i j,
      unitAdj (Matrix ι ι ℂ)
          (unitExp ((π * Complex.I : ℂ) • Matrix.diagonal d)) x i j =
        Complex.exp (π * Complex.I * (d i - d j)) * x i j := by
    intro i j
    rw [← Matrix.diagonal_smul, matrix_diagonal_adjoint]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
  constructor
  · intro hx i j hne
    have hentry := congrArg (fun m : Matrix ι ι ℂ => m i j) hx
    rw [h i j] at hentry
    have hexp : Complex.exp (π * Complex.I * (d i - d j)) = 1 := by
      apply mul_right_cancel₀ hne
      simpa using hentry
    exact (exp_pi_I_iff _).mp hexp
  · intro H
    ext i j
    rw [h i j]
    by_cases hxy : x i j = 0
    · simp [hxy]
    · obtain ⟨k, hk⟩ := H i j hxy
      have hexp : Complex.exp (π * Complex.I * (d i - d j)) = 1 :=
        (exp_pi_I_iff _).mpr ⟨k, hk⟩
      rw [hexp, one_mul]

theorem matrix_central_negative {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (-1 : (Matrix ι ι ℂ)ˣ) ∈ Subgroup.center ((Matrix ι ι ℂ)ˣ) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Units.ext
  simp

theorem matrix_half_integral_coset (a b : ℂ) :
    Complex.exp (2 * π * Complex.I * a) = Complex.exp (π * Complex.I * b) ↔ ∃ k : ℤ, a = b / 2 + k := by
  rw [Complex.exp_eq_exp_iff_exp_sub_eq_one]
  have hdiff :
      2 * π * Complex.I * a - π * Complex.I * b =
        π * Complex.I * (2 * a - b) := by
    ring
  rw [hdiff, exp_pi_I_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    linear_combination (1 / 2 : ℂ) * hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    ring

theorem matrix_length_sign (n : ℕ) :
    Complex.exp (π * Complex.I * ((n : ℂ) - 1)) = (-1 : ℂ) ^ (n + 1) := by
  have h : π * Complex.I * ((n : ℂ) - 1) =
      (n : ℂ) * (π * Complex.I) - π * Complex.I := by
    ring
  rw [h, Complex.exp_sub_pi_mul_I, Complex.exp_natCast_mul,
    Complex.exp_pi_mul_I, pow_succ]
  ring

theorem matrix_standard_centralizer_grade {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ) :
    Commute (matrixPrincipal n) x ↔ ∃ d : Fin n → ℂ, x = Matrix.diagonal d := by
  rw [matrixPrincipal]
  apply matrix_diagonal_centralizer
  intro i j h
  have hmul : (2 : ℂ) * ((j.val : ℂ) - (i.val : ℂ)) = 0 := by
    rw [← matrix_standard_weight]
    exact sub_eq_zero.mpr h
  have hsub : (j.val : ℂ) - (i.val : ℂ) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hval : (j.val : ℂ) = (i.val : ℂ) := sub_eq_zero.mp hsub
  exact Fin.ext (Nat.cast_injective hval.symm)

end BMSZ.Counting.Analytic
