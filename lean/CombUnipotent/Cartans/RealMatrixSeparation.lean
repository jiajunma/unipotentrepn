import CombUnipotent.Cartans.RealMatrixOdd

/-! # Every normalizer preserves the single unpaired real axis -/

noncomputable section

namespace BMSZ.Counting.RealMatrix
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines
variable {t s r : ℕ} {A : Type} [DecidableEq A]

theorem separates_one (i : LinesOf t s r A) : probe i i ≠ 1 := by
  intro he
  have hi : i ≠ Paired.swap _ i := by rcases i with ⟨i,_|_⟩ <;> simp
  have hs := (probe_torus i).1 i
  rw [he,one_mul] at hs
  exact probe_separates hi (he.trans hs.symm)

variable [Fintype A]

attribute [local instance] oddDecidable

def normalizes (M : Odd (LinesOf t s r A)) : Prop :=
  (∀ z, Torus z → ∃ w, Torus w ∧
    M * Matrix.diagonal (extend z) = Matrix.diagonal (extend w) * M) ∧
  (∀ w, Torus w → ∃ z, Torus z ∧
    M * Matrix.diagonal (extend z) = Matrix.diagonal (extend w) * M)

theorem preserve_axis {M : Odd (LinesOf t s r A)} (h : normalizes M) :
    ∃ N a, M = augment N a := by
  refine ⟨Matrix.of (fun i j ↦ M (inl i) (inl j)), M (inr ()) (inr ()),?_⟩
  ext (i|i) (j|j)
  · rfl
  · change M (inl i) (inr j) = 0
    by_contra hn
    obtain ⟨z,_,he⟩ := h.2 (probe i) (probe_torus i)
    have hp := congrArg (fun N ↦ N (inl i) (inr j)) he
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,extend,Sum.elim_inr,Sum.elim_inl] at hp
    apply separates_one i
    apply mul_right_cancel₀ hn
    rw [← hp,mul_one,one_mul]
  · change M (inr i) (inl j) = 0
    by_contra hn
    obtain ⟨w,_,he⟩ := h.1 (probe j) (probe_torus j)
    have hp := congrArg (fun N ↦ N (inr i) (inl j)) he
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,extend,Sum.elim_inr,Sum.elim_inl] at hp
    apply separates_one j
    apply mul_left_cancel₀ hn
    rw [hp,mul_one,one_mul]
  · rfl

theorem normalizes_iff (M : Matrix (LinesOf t s r A) (LinesOf t s r A) ℂ) (a : ℂ) :
    normalizes (augment M a) ↔ Normalizes M := by
  simp [normalizes,Normalizes,← augment_diag,augment_mul,augment_eq]

end BMSZ.Counting.RealMatrix
