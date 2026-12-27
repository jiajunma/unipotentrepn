import CombUnipotent.Cartans.RealTorusDiagonal

/-! # The fixed real line in an odd orthogonal Cartan -/

noncomputable section

namespace BMSZ.Counting.RealMatrix
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped ComplexConjugate Real

open Sum Lines RealTorus
variable {I : Type}

abbrev Odd (I : Type) := Matrix (I ⊕ Unit) (I ⊕ Unit) ℂ

/-- Adjoin the unpaired real axis. -/
def augment (M : Matrix I I ℂ) (a : ℂ) : Odd I :=
  Matrix.fromBlocks M 0 0 (Matrix.of fun _ _ ↦ a)

theorem augment_eq {M N : Matrix I I ℂ} {a b : ℂ} :
    augment M a = augment N b ↔ M = N ∧ a = b := by
  constructor
  · intro he
    exact ⟨Matrix.ext fun i j ↦ congrArg (fun x ↦ x (inl i) (inl j)) he,
      congrArg (fun x ↦ x (inr ()) (inr ())) he⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem augment_mul [Fintype I] (M N : Matrix I I ℂ) (a b : ℂ) :
    augment M a * augment N b = augment (M*N) (a*b) := by
  simp [augment,Matrix.fromBlocks_multiply]
  ext i j
  simp [Matrix.mul_apply]

theorem augment_transpose (M : Matrix I I ℂ) (a : ℂ) :
    (augment M a).transpose = augment M.transpose a := by
  rw [augment,Matrix.fromBlocks_transpose,Matrix.transpose_zero]
  rfl

theorem augment_conj (M : Matrix I I ℂ) (a : ℂ) :
    (augment M a).map (starRingEnd ℂ) = augment (M.map (starRingEnd ℂ)) (conj a) := by
  ext (i|i) (j|j) <;> simp [augment]

theorem augment_det [DecidableEq I] [Fintype I] (M : Matrix I I ℂ) (a : ℂ) :
    (augment M a).det = M.det * a := by
  rw [augment,Matrix.det_fromBlocks_zero₂₁,Matrix.det_unique (n := Unit)]
  rfl

def extend (z : I → ℂ) := Sum.elim z (fun _ : Unit ↦ (1 : ℂ))

theorem augment_diag [DecidableEq I] (z : I → ℂ) :
    augment (Matrix.diagonal z) 1 = Matrix.diagonal (extend z) := by
  ext (i|i) (j|j) <;> simp [augment,Matrix.diagonal_apply,extend]

variable {t s r : ℕ} {A : Type} [DecidableEq A] [Fintype A]

local instance oddDecidable : DecidableEq (LinesOf t s r A ⊕ Unit) :=
  fun i j ↦ instDecidableEqSum i j

def special (ε : ℂ) (M : Odd (LinesOf t s r A)) : Prop :=
  M * augment (gram _) ε * M.transpose = augment (gram _) ε ∧
  M.det = 1 ∧
  augment (J t s r A) 1 * M = M.map (starRingEnd ℂ) * augment (J t s r A) 1

theorem special_iff (ε : ℂ) (M : Matrix (LinesOf t s r A) (LinesOf t s r A) ℂ) (a : ℂ) :
    special ε (augment M a) ↔
      (M * gram _ * M.transpose = gram _ ∧ a * ε * a = ε) ∧
      M.det * a = 1 ∧ Compatible M ∧ a = conj a := by
  rw [special,augment_det M a]
  simp only [augment_transpose,augment_conj,augment_mul,augment_eq,one_mul,mul_one,Compatible]

theorem torus_odd (ε : ℂ) (z : LinesOf t s r A → ℂ) :
    special ε (Matrix.diagonal (extend z)) ↔ Torus z := by
  rw [← augment_diag z,special_iff,torus_iff]
  simp [SpecialReal]

end BMSZ.Counting.RealMatrix
