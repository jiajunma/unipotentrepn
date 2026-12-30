import CombUnipotent.Howe.HarishOpposite
import CombUnipotent.Annihilator.FaithfulGenerator

/-! # The three triangular summands inside the matrix enveloping algebra -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest AdjointSpace UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

def aboveLines (f : Family) (n : ℕ) : Submodule ℂ (f.Lie n) where
  carrier := {x | Upper x.val}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := by
    intro x y hx hy i j h
    change x.val i j + y.val i j = 0
    rw [hx i j h,hy i j h,add_zero]
  smul_mem' := by
    intro c x hx i j h
    change c * x.val i j = 0
    rw [hx i j h,mul_zero]

def belowLines (f : Family) (n : ℕ) : Submodule ℂ (f.Lie n) where
  carrier := {x | Lower x.val}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := by
    intro x y hx hy i j h
    change x.val i j + y.val i j = 0
    rw [hx i j h,hy i j h,add_zero]
  smul_mem' := by
    intro c x hx i j h
    change c * x.val i j = 0
    rw [hx i j h,mul_zero]

theorem split_matrix (x : f.Lie n) :
    ∃ p ∈ aboveLines f n, ∃ m ∈ belowLines f n, ∃ t : matrixDiagonal f n, x = p+m+t.val := by
  let m : f.Lie n := ⟨strictLower x.val,strictLower_mem x⟩
  let t : matrixDiagonal f n :=
    ⟨⟨Matrix.diagonal (Matrix.diag x.val),diagonal_part_mem x⟩,Matrix.isDiag_diagonal _⟩
  refine ⟨x-m-t.val,?_,m,?_,t,by abel⟩
  · intro i j h
    change (x.val i j - strictLower x.val i j) - Matrix.diagonal (Matrix.diag x.val) i j = 0
    rcases h.eq_or_lt with e|e
    · subst j
      simp [strictLower]
    · simp [strictLower,e,e.ne']
  · intro i j h
    change strictLower x.val i j = 0
    simp [strictLower,not_lt.mpr h]

def matrixLetter (f : Family) (n : ℕ) : f.Lie n →ₗ[ℂ] f.U n :=
  (ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n).toLinearMap

theorem matrixLetter_injective (f : Family) (n : ℕ) : Function.Injective (matrixLetter f n) :=
  (matrixData f n).gen_injective (matrixFlag f n).reductive

def diagonalLetter (f : Family) (n : ℕ) : matrixDiagonal f n →ₗ[ℂ] f.U n :=
  (matrixLetter f n).comp (matrixDiagonal f n).incl.toLinearMap

def diagonalRead (f : Family) (n : ℕ) :
    LinearMap.range (diagonalLetter f n) ≃ₗ[ℂ] matrixDiagonal f n :=
  (LinearEquiv.ofInjective (diagonalLetter f n)
    (fun _ _ h ↦ Subtype.ext (matrixLetter_injective f n h))).symm

theorem diagonalRead_val (t : LinearMap.range (diagonalLetter f n)) :
    matrixLetter f n (diagonalRead f n t).val = t.val :=
  congrArg Subtype.val ((diagonalRead f n).symm_apply_apply t)

end BMSZ.Theory.Paper.JAMS.Family
