import CombUnipotent.Analytic.MatrixGrading

/-! # Diagonal exponentials and the central elements of square one -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_central_involution {ι : Type*} [Fintype ι] [DecidableEq ι] {u : (Matrix ι ι ℂ)ˣ}
    (hc : u ∈ Subgroup.center ((Matrix ι ι ℂ)ˣ)) (hu : u ^ 2 = 1) :
    u = 1 ∨ u = -1 := by
  obtain ⟨z, hz⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hc
  rcases isEmpty_or_nonempty ι with hι | hι
  · left
    letI : IsEmpty ι := hι
    apply Units.ext
    ext i j
    exact isEmptyElim i
  · obtain ⟨i⟩ := hι
    letI : Nonempty ι := ⟨i⟩
    have huval : u.val ^ 2 = (1 : Matrix ι ι ℂ) := by
      have h := congrArg (fun v : (Matrix ι ι ℂ)ˣ => v.val) hu
      simpa using h
    have hs : Matrix.scalar ι (z ^ 2) = Matrix.scalar ι (1 : ℂ) := by
      rw [map_pow, map_one, hz]
      exact huval
    have hz2 : z ^ 2 = 1 := by
      have h := congrArg (fun M : Matrix ι ι ℂ => M i i) hs
      simpa using h
    rcases sq_eq_one_iff.mp hz2 with hz1 | hz1
    · left
      apply Units.ext
      change u.val = (1 : Matrix ι ι ℂ)
      rw [← hz, hz1, map_one]
    · right
      apply Units.ext
      change u.val = (-1 : Matrix ι ι ℂ)
      rw [← hz, hz1, map_neg, map_one]

theorem matrix_diagonal_ad_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (x : Matrix ι ι ℂ) (i j : ι) :
    (⁅Matrix.diagonal d, x⁆ : Matrix ι ι ℂ) i j = (d i - d j) * x i j := by
  change (Matrix.diagonal d * x - x * Matrix.diagonal d) i j = (d i - d j) * x i j
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem matrix_diagonal_exponential {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (t : ℂ) :
    (↑(unitExp (t • Matrix.diagonal d)) : Matrix ι ι ℂ) = Matrix.diagonal (fun i => Complex.exp (t * d i)) := by
  change NormedSpace.exp (t • Matrix.diagonal d) = _
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  simp [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]

theorem matrix_standard_opposite {n : ℕ} (i : Fin n) :
    standardDiagonal n i.rev = -standardDiagonal n i := by
  simp only [standardDiagonal, Fin.val_rev]
  rw [Nat.cast_sub (Nat.succ_le_of_lt i.isLt)]
  push_cast
  ring

end BMSZ.Counting.Analytic
