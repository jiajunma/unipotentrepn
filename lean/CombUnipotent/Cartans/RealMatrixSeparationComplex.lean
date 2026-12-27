import CombUnipotent.Cartans.RealMatrixSeparation

/-! # The complex diagonal family separates the paired lines and the residual line -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.ComplexWeyl
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines
variable {t s r : ℕ} {A : Type} [DecidableEq A] [Fintype A]

attribute [local instance] oddDecidable

def normalizes (M : Odd (LinesOf t s r A)) : Prop :=
  (∀ z, Reciprocal z → ∃ w, Reciprocal w ∧
    M * Matrix.diagonal (extend z) = Matrix.diagonal (extend w) * M) ∧
  (∀ w, Reciprocal w → ∃ z, Reciprocal z ∧
    M * Matrix.diagonal (extend z) = Matrix.diagonal (extend w) * M)

theorem preserve_axis {M : Odd (LinesOf t s r A)} (h : normalizes M) :
    ∃ N a, M = augment N a := by
  refine ⟨Matrix.of (fun i j ↦ M (inl i) (inl j)), M (inr ()) (inr ()),?_⟩
  ext (i|i) (j|j)
  · rfl
  · change M (inl i) (inr j) = 0
    by_contra hn
    obtain ⟨z,_,he⟩ := h.2 (probe i) (probe_torus i).1
    have hp := congrArg (fun N ↦ N (inl i) (inr j)) he
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,extend,Sum.elim_inr,Sum.elim_inl] at hp
    apply separates_one i
    apply mul_right_cancel₀ hn
    rw [← hp,mul_one,one_mul]
  · change M (inr i) (inl j) = 0
    by_contra hn
    obtain ⟨w,_,he⟩ := h.1 (probe j) (probe_torus j).1
    have hp := congrArg (fun N ↦ N (inr i) (inl j)) he
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,extend,Sum.elim_inr,Sum.elim_inl] at hp
    apply separates_one j
    apply mul_left_cancel₀ hn
    rw [hp,mul_one,one_mul]
  · rfl

variable {M : Matrix (LinesOf t s r A) (LinesOf t s r A) ℂ} {a : ℂ}

theorem same_column (h : normalizes (augment M a)) {x i j : LinesOf t s r A}
    (hi : M x i ≠ 0) (hj : M x j ≠ 0) : i = j := by
  obtain ⟨w,_,he⟩ := h.1 _ (probe_torus i).1
  rw [← augment_diag,← augment_diag,augment_mul,augment_mul,augment_eq] at he
  have hw (y : LinesOf t s r A) (hy : M x y ≠ 0) : probe i y = w x := by
    have ha := congrArg (fun D : Matrix _ _ ℂ ↦ D x y) he.1
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (w x)] at ha
    exact mul_left_cancel₀ hy ha
  by_contra hn
  exact probe_separates hn ((hw i hi).trans (hw j hj).symm)

theorem monomial (hd : M.det ≠ 0) (h : normalizes (augment M a)) :
    ∃ p z, M = matrix p z := by
  have hr (i : LinesOf t s r A) : ∃ j, M i j ≠ 0 := by
    by_contra! hz
    exact hd (Matrix.det_eq_zero_of_row_eq_zero i hz)
  choose q hq using hr
  have hs : Function.Surjective q := by
    intro j
    by_contra! hj
    apply hd
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    by_contra hi
    exact hj i (same_column h (hq i) hi)
  let p := Equiv.ofBijective q (Finite.surjective_iff_bijective.mp hs)
  refine ⟨p,fun i ↦ M i (q i),?_⟩
  ext i j
  rw [matrix_apply]
  split
  · next he => rw [← he]; rfl
  · next hn =>
    by_contra hij
    exact hn (same_column h (hq i) hij)

end BMSZ.Counting.RealMatrix.ComplexWeyl
