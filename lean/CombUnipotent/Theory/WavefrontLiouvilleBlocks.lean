import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # The determinant of a skew form with a paired outside block -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Matrix
open scoped Classical

variable {ι κ : Type}

def swapOutside (ι κ : Type) : Equiv.Perm (ι ⊕ κ ⊕ ι) where
  toFun
    | .inl i => .inr (.inr i)
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr i) => .inl i
  invFun
    | .inl i => .inr (.inr i)
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr i) => .inl i
  left_inv := by rintro (i | i | i) <;> rfl
  right_inv := by rintro (i | i | i) <;> rfl

variable [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]

theorem det_lower (A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (B : Matrix ι ι ℝ)
    (H : Matrix κ κ ℝ) (h₁ : ∀ i j, A (.inl i) (.inl j) = B i j)
    (h₂ : ∀ i j, A (.inl i) (.inr j) = 0) (h₃ : ∀ i j, A (.inr i) (.inr j) = H i j) :
    A.det = B.det * H.det := by
  have h : A = Matrix.fromBlocks B 0 A.toBlocks₂₁ H := by
    ext (i|i) (j|j)
    · exact h₁ i j
    · exact h₂ i j
    · rfl
    · exact h₃ i j
  rw [h,Matrix.det_fromBlocks_zero₁₂]

theorem det_paired (A : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) ℝ)
    (B : Matrix ι ι ℝ) (H : Matrix κ κ ℝ)
    (hs : ∀ i j, A i j + A j i = 0)
    (h₁ : ∀ i j, A (.inl i) (.inl j) = 0)
    (h₂ : ∀ i j, A (.inr (.inl i)) (.inl j) = 0)
    (h₃ : ∀ i j, A (.inr (.inr i)) (.inl j) = B i j)
    (h₄ : ∀ i j, A (.inr (.inl i)) (.inr (.inl j)) = H i j) :
    |A.det| = |H.det| * |B.det| ^ 2 := by
  let L := A.submatrix id (swapOutside ι κ)
  have e : L.det = (-Bᵀ).det * L.toBlocks₂₂.det := by
    apply det_lower
    · intro i j
      exact (eq_neg_of_add_eq_zero_left (hs _ _)).trans (congrArg Neg.neg (h₃ j i))
    · rintro i (j|j)
      · exact (eq_neg_of_add_eq_zero_left (hs _ _)).trans
          ((congrArg Neg.neg (h₂ j i)).trans neg_zero)
      · exact h₁ i j
    · exact fun _ _ ↦ rfl
  have e' : L.toBlocks₂₂.det = H.det * B.det := det_lower _ H B h₄ h₂ h₃
  have h : |L.det| = |A.det| := by
    unfold L
    rw [Matrix.det_permute',abs_mul,abs_unit_intCast,one_mul]
  rw [← h,e,e',Matrix.det_neg,Matrix.det_transpose,abs_mul,abs_mul,abs_mul,abs_pow,abs_neg,
    abs_one,one_pow]
  ring

end BMSZ.Theory.WavefrontRow.Incidence.Germs
