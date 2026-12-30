import CombUnipotent.AC.HomAxes

/-! # Factoring the creation determinant by either index -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical

variable {κ ι η : Type} [Fintype κ] [Fintype ι] [Fintype η]
  [DecidableEq κ] [DecidableEq ι] [DecidableEq η]

theorem mixed_slices (e : κ × ι ≃ η) (σ : η → Bool) (A B : Matrix ι ι ℂ) :
    (mix σ (along e A) (along e B)).det =
      ∏ a, (mix (fun i ↦ σ (e (a,i))) A B).det := by
  let f := (Equiv.prodComm ι κ).trans e
  let D := fun a ↦ mix (fun i ↦ σ (e (a,i))) A B
  have hf : (mix σ (along e A) (along e B)).submatrix f f = blockDiagonal D := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change mix σ (along e A) (along e B) (e (a,i)) (e (b,j)) =
      blockDiagonal D (i,a) (j,b)
    rw [blockDiagonal_apply']
    by_cases h : a = b
    · subst b
      simp only [mix,Matrix.of_apply,along_entry,D,ite_true]
    simp only [mix,Matrix.of_apply,along_entry,ite_eq_right h,ite_self]
  rw [← Matrix.det_submatrix_equiv_self f,hf,Matrix.det_blockDiagonal]

end BMSZ.AC.TypeA.HomCompact
