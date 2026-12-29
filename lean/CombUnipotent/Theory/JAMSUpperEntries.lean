import CombUnipotent.Theory.JAMSUpperMatrices

/-! # Entry tests, upper brackets and the strict lower projection -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem upper_iff_entries {f : Family} {n : ℕ} (x : f.Lie n) :
    x ∈ matrixUpper f n ↔ ∀ i j, j < i → x.val i j = 0 := by
  change x.val.IsUpperTriangular ↔ ∀ i j, j < i → x.val i j = 0
  constructor
  · intro h i j hij
    exact h hij
  · intro h i j hij
    exact h i j hij

theorem diagonal_le_upper (f : Family) (n : ℕ) :
    matrixDiagonal f n ≤ matrixUpper f n := by
  intro x hx
  change x.val.IsUpperTriangular
  intro i j hij
  have hd : x.val.IsDiag := (mem_matrix_diagonal x).mp hx
  apply hd
  exact ne_of_gt hij

theorem upper_bracket_diagonal {f : Family} {n : ℕ} (x y : matrixUpper f n) :
    Matrix.diag (⁅x.val,y.val⁆ : f.Lie n).val = 0 := by
  change Matrix.diag (x.val.val * y.val.val - y.val.val * x.val.val) = 0
  have hx : x.val.val.BlockTriangular id := x.property
  have hy : y.val.val.BlockTriangular id := y.property
  rw [Matrix.diag_sub,
    Matrix.BlockTriangular.diag_mul Function.injective_id hx hy,
    Matrix.BlockTriangular.diag_mul Function.injective_id hy hx]
  exact sub_eq_zero.mpr (mul_comm _ _)

theorem strictLower_mem {f : Family} {n : ℕ} (x : f.Lie n) :
    strictLower x.val ∈ skewAdjointMatricesLieSubalgebra (f.gram n) := by
  classical
  have hrev : ∀ i j : Fin n, i.rev < j.rev ↔ j < i := by
    intro i j
    change i.rev.val < j.rev.val ↔ j.val < i.val
    simp only [Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    omega
  apply (classical_entry (f := f) (strictLower x.val)).mpr
  intro i j
  by_cases h : j < i
  · have h' : i.rev < j.rev := (hrev i j).mpr h
    simpa [strictLower, h, h'] using
      (classical_entry (f := f) x.val).mp x.property i j
  · have h' : ¬i.rev < j.rev := fun hh ↦ h ((hrev i j).mp hh)
    simp [strictLower, h, h']

theorem strictLower_star_upper {n : ℕ} (A : Mat n) :
    (strictLower A)ᴴ.IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  simp only [Matrix.conjTranspose_apply, strictLower, Matrix.of_apply]
  rw [if_neg (lt_asymm hij)]
  simp

theorem strictLower_zero_iff {n : ℕ} (A : Mat n) :
    strictLower A = 0 ↔ A.IsUpperTriangular := by
  constructor
  · intro h i j hji
    change j < i at hji
    have h' : strictLower A i j = 0 := congrArg (fun M : Mat n ↦ M i j) h
    simpa only [strictLower, Matrix.of_apply, if_pos hji] using h'
  · intro h
    apply Matrix.ext
    intro i j
    by_cases hji : j < i
    · simpa only [strictLower, Matrix.of_apply, if_pos hji, Matrix.zero_apply] using h hji
    · simp only [strictLower, Matrix.of_apply, if_neg hji, Matrix.zero_apply]

end BMSZ.Theory.Paper.JAMS.Family
