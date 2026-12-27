import CombUnipotent.Theory.GoodUnitaryFairBlocks
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Determinants of block sums with unequal block sizes -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open Matrix

variable {I : Type} {A : I → Type}

def fiber (A : I → Type) (i : I) : A i ≃ {p : Σ j, A j // p.1 = i} where
  toFun a := ⟨⟨i,a⟩,rfl⟩
  invFun p := cast (congrArg A p.property) p.val.2
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨j,a⟩,h⟩
    change j = i at h
    subst j
    rfl

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

theorem block_entry_det (M : ∀ i, Matrix (A i) (A i) ℂ) (i : I) :
    ((Matrix.blockDiagonal' M).toSquareBlock Sigma.fst i).det = (M i).det := by
  rw [← Matrix.det_submatrix_equiv_self (fiber A i)]
  congr 1
  ext x y
  simp [fiber,Matrix.toSquareBlock]

theorem sigma_det (M : ∀ i, Matrix (A i) (A i) ℂ) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have ht : (Matrix.blockDiagonal' M).BlockTriangular Sigma.fst := by
    intro i j h
    rw [Matrix.blockDiagonal'_apply,dite_eq_right h.ne.symm]
  exact ht.det_fintype.trans (Finset.prod_congr rfl fun i _ ↦ block_entry_det M i)

end BMSZ.Theory.GoodUnitary.Fair
