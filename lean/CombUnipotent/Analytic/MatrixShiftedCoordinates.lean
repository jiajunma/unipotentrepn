import CombUnipotent.Analytic.MatrixDiagonalAction
import CombUnipotent.Analytic.DiagonalLieWeights
import CombUnipotent.Analytic.StandardDiagonalPeriods
import CombUnipotent.Analytic.DerivativeMaps

/-! # The scalar and half-integral lattices of a diagonal -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_diagonal_scalar_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (b : ℂ) :
    (↑(unitExp ((π * Complex.I : ℂ) • Matrix.diagonal d)) : Matrix ι ι ℂ) = Matrix.scalar ι (Complex.exp (π * Complex.I * b)) ↔ ∀ i, ∃ k : ℤ, d i - b = 2 * (k : ℂ) := by
  rw [matrix_diagonal_exponential]
  constructor
  · intro h i
    have hi := congrArg (fun M : Matrix ι ι ℂ => M i i) h
    have hi' : Complex.exp (π * Complex.I * d i) =
        Complex.exp (π * Complex.I * b) := by
      simpa [Matrix.scalar_apply] using hi
    have hi'' : Complex.exp
        (π * Complex.I * d i - π * Complex.I * b) = 1 :=
      Complex.exp_eq_exp_iff_exp_sub_eq_one.mp hi'
    rw [← mul_sub] at hi''
    exact (exp_pi_I_iff (d i - b)).mp hi''
  · intro h
    ext i j
    by_cases hij : i = j
    · subst j
      have hexp : Complex.exp (π * Complex.I * d i) =
          Complex.exp (π * Complex.I * b) := by
        apply Complex.exp_eq_exp_iff_exp_sub_eq_one.mpr
        rw [← mul_sub]
        exact (exp_pi_I_iff (d i - b)).mpr (h i)
      simpa [Matrix.scalar_apply] using hexp
    · simp [Matrix.scalar_apply, hij]

theorem matrix_scalar_half_period {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (b : ℂ) :
    (↑(unitExp ((2 * π * Complex.I : ℂ) • Matrix.diagonal d)) : Matrix ι ι ℂ) = Matrix.scalar ι (Complex.exp (π * Complex.I * b)) ↔ ∀ i, ∃ k : ℤ, d i = b / 2 + k := by
  rw [matrix_diagonal_exponential]
  constructor
  · intro h i
    apply (matrix_half_integral_coset (d i) b).mp
    have hii := congrArg (fun m : Matrix ι ι ℂ => m i i) h
    simpa [Matrix.scalar_apply] using hii
  · intro h
    ext i j
    by_cases hij : i = j
    · subst j
      have hi := (matrix_half_integral_coset (d i) b).mpr (h i)
      simpa [Matrix.scalar_apply] using hi
    · simp [Matrix.scalar_apply, hij]

theorem matrix_principal_eigenvalue_iff {n : ℕ} (z : ℂ) :
    (toEnd ℂ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) (matrixPrincipal n)).HasEigenvalue z ↔ ∃ i j : Fin n, z = 2 * ((j.val : ℂ) - i.val) := by
  constructor
  · intro h
    simp only [matrixPrincipal] at h
    change _ ≠ ⊥ at h
    rw [Submodule.ne_bot_iff] at h
    obtain ⟨x, hx, hx0⟩ := h
    rw [Module.End.mem_eigenspace_iff] at hx
    have hbr : ⁅Matrix.diagonal (standardDiagonal n), x⁆ = z • x := by
      exact hx
    have hex : ∃ i j : Fin n, x i j ≠ 0 := by
      by_contra hzero
      apply hx0
      apply Matrix.ext
      intro i j
      change x i j = 0
      exact Classical.byContradiction fun hne => hzero ⟨i, j, hne⟩
    obtain ⟨i, j, hij⟩ := hex
    refine ⟨i, j, ?_⟩
    rw [← matrix_standard_weight i j]
    exact ((matrix_weight_support (standardDiagonal n) x z).mp hbr i j hij).symm
  · rintro ⟨i, j, rfl⟩
    rw [← matrix_standard_weight i j]
    simpa only [matrixPrincipal] using
      (matrix_diagonal_difference_eigenvalue (standardDiagonal n) i j)

theorem matrix_even_weight_center {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (h : ∀ i j, ∃ k : ℤ, d i - d j = 2 * (k : ℂ)) :
    unitExp ((π * Complex.I : ℂ) • Matrix.diagonal d) ∈ Subgroup.center ((Matrix ι ι ℂ)ˣ) := by
  apply (unit_adjoint_center_test _).mpr
  intro x
  apply (fixed_unit_iff _ x).mp
  apply (matrix_adjoint_period_entries d x).mpr
  exact fun i j _ => h i j

end BMSZ.Counting.Analytic
