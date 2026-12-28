import CombUnipotent.Theory.SiegelColumnsRows

/-! # A standard reverse-paired matrix for compact types B and C -/

noncomputable section

namespace BMSZ.Theory.SiegelBasis
open BMSZ.Theory Analysis
open scoped Classical ComplexConjugate Matrix
open Module SiegelGenerator

variable {m n : ℕ} {b : Bool}
  {i j : Fin m}

def degree (b : Bool) (n : ℕ) := if b then 2*n else 2*n+1

def phase (b : Bool) (i : Fin m) : ℂ :=
  if i < i.rev then 1 else SiegelGenerator.sign b

theorem fixed (b : Bool) (i : Fin m) : conj (phase b i) = phase b i := by
  cases b <;> simp [phase,SiegelGenerator.sign,apply_ite (starRingEnd ℂ)]

theorem square (b : Bool) (i : Fin m) : phase b i * phase b i = 1 := by
  unfold phase
  split
  · exact one_mul _
  exact sign_square _

theorem reversed (h : m = degree b n) (i : Fin m) :
    phase b i.rev = SiegelGenerator.sign b * phase b i := by
  rcases lt_trichotomy i i.rev with hi|hi|hi
  · simp only [phase,Fin.rev_rev,ite_eq_left hi,ite_eq_right hi.not_gt,mul_one]
  · have he : b = false := by
      cases b
      · rfl
      have ht := congrArg Fin.val hi
      rw [Fin.val_rev] at ht
      change m = 2*n at h
      omega
    rw [hi.symm,he]
    simp [phase,SiegelGenerator.sign]
  simp only [phase,Fin.rev_rev,ite_eq_left hi,ite_eq_right hi.not_gt,sign_square]

def matrix (b : Bool) (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ if j = i.rev then phase b i else 0

theorem evaluate (b : Bool) (v : Fin m → ℂ) (i : Fin m) :
    (matrix b m *ᵥ v) i = phase b i * v i.rev := by
  simp only [matrix,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem dual (b : Bool) (v : Fin m → ℂ) (i : Fin m) :
    ((matrix b m)ᵀ *ᵥ v) i = phase b i.rev * v i.rev := by
  have he (j : Fin m) : i = j.rev ↔ j = i.rev :=
    ⟨fun h ↦ by rw [h,Fin.rev_rev],fun h ↦ by rw [h,Fin.rev_rev]⟩
  simp only [matrix,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.of_apply,he,
    ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end BMSZ.Theory.SiegelBasis
