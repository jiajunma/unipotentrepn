import CombUnipotent.Analytic.MatrixGrading

/-! # Regular diagonal centralizers, phases and the adjoint action -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_diagonal_centralizer {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℂ}
    (hd : Function.Injective d) (x : Matrix ι ι ℂ) :
    Commute (Matrix.diagonal d) x ↔ ∃ e : ι → ℂ, x = Matrix.diagonal e := by
  constructor
  · intro h
    change Matrix.diagonal d * x = x * Matrix.diagonal d at h
    refine ⟨fun i => x i i, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal]
    · have h' : d i * x i j = x i j * d j := by
        have h'' := congrArg (fun m : Matrix ι ι ℂ => m i j) h
        simpa [Matrix.mul_apply, Matrix.diagonal] using h''
      have hmul : d i * x i j = d j * x i j := by
        calc
          d i * x i j = x i j * d j := h'
          _ = d j * x i j := mul_comm _ _
      have hx : x i j = 0 := by
        by_contra hx0
        have hdi : d i = d j := mul_right_cancel₀ hx0 hmul
        exact hij (hd hdi)
      simp [Matrix.diagonal, hij, Ne.symm hij, hx]
  · rintro ⟨e, rfl⟩
    change Matrix.diagonal d * Matrix.diagonal e = Matrix.diagonal e * Matrix.diagonal d
    simp only [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    exact mul_comm _ _

theorem matrix_diagonal_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (x : Matrix ι ι ℂ) (i j : ι) :
    unitAdj (Matrix ι ι ℂ) (unitExp (Matrix.diagonal d)) x i j = Complex.exp (d i - d j) * x i j := by
  have hneg : (-Matrix.diagonal d : Matrix ι ι ℂ) = Matrix.diagonal (-d) := by
    ext a b
    by_cases h : a = b <;> simp [Matrix.diagonal_apply, h]
  change ((NormedSpace.exp (Matrix.diagonal d) * x) *
    NormedSpace.exp (-Matrix.diagonal d)) i j = _
  rw [hneg]
  simp only [Matrix.exp_diagonal]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  simp only [Pi.coe_exp, Pi.neg_apply, ← Complex.exp_eq_exp_ℂ]
  rw [sub_eq_add_neg, Complex.exp_add]
  ac_rfl

theorem matrix_standard_weight {n : ℕ} (i j : Fin n) :
    standardDiagonal n i - standardDiagonal n j = 2 * ((j.val : ℂ) - i.val) := by
  unfold standardDiagonal
  ring

theorem matrix_standard_phase {n : ℕ} (i : Fin n) :
    Complex.exp (π * Complex.I * standardDiagonal n i) = Complex.exp (π * Complex.I * ((n : ℂ)-1)) := by
  have h : π * Complex.I * standardDiagonal n i =
      π * Complex.I * ((n : ℂ) - 1) +
        ((-i.val : ℤ) : ℂ) * (2 * π * Complex.I) := by
    simp only [standardDiagonal]
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end BMSZ.Counting.Analytic
