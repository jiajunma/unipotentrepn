import CombUnipotent.Theory.GoodUnitaryFairRadical

/-! # The action on the trace dual is the contragredient of Levi conjugation -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open Matrix
open scoped Kronecker

namespace Blocks
variable {pq : Signs} (B : Blocks pq)

def blockMatrix (x : B.Levi) : B.Endomorphisms :=
  blockDiagonal' (fun i ↦ (B.entry i x).val)

theorem block_upper (x : B.Levi) : B.blockMatrix x ∈ B.band 0 :=
  B.upper_iff.mpr (blockTriangular_blockDiagonal' _)

theorem block_left (x : B.Levi) (X : B.Endomorphisms) (i j : B.Index) :
    B.piece (B.blockMatrix x * X) i j = (B.entry i x).val * B.piece X i j := by
  ext k l
  rw [piece,submatrix_apply,Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp only [blockMatrix,blockDiagonal'_apply_eq]
    rfl
  · intro u _ h
    apply Finset.sum_eq_zero
    intro v _
    rw [blockMatrix,blockDiagonal'_apply_ne _ _ _ h.symm,zero_mul]
  · simp

theorem block_right (x : B.Levi) (X : B.Endomorphisms) (i j : B.Index) :
    B.piece (X * B.blockMatrix x) i j = B.piece X i j * (B.entry j x).val := by
  ext k l
  rw [piece,submatrix_apply,Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single j]
  · simp only [blockMatrix,blockDiagonal'_apply_eq]
    rfl
  · intro u _ h
    apply Finset.sum_eq_zero
    intro v _
    rw [blockMatrix,blockDiagonal'_apply_ne _ _ _ h,mul_zero]
  · simp

def adjoint (x : B.Levi) (X : B.band 1) : B.band 1 :=
  ⟨B.blockMatrix x * X.val * B.blockMatrix x⁻¹,
    B.band_mul (B.band_mul (B.block_upper x) X.property) (B.block_upper x⁻¹)⟩

theorem piece_adjoint (x : B.Levi) (X : B.band 1) (i j : B.Index) :
    B.piece (B.adjoint x X).val i j =
      (B.entry i x).val * B.piece X.val i j * ((B.entry j x)⁻¹).val := by
  change B.piece (B.blockMatrix x * X.val * B.blockMatrix x⁻¹) i j = _
  rw [B.block_right,B.block_left,map_inv]

theorem pair_transpose (x : B.Levi) (X : B.band 1) (i j : B.Index) :
    (B.pairAction i j x)ᵀ *ᵥ vec (B.piece X.val i j)ᵀ =
      vec (B.piece (B.adjoint x⁻¹ X).val i j)ᵀ := by
  change (((B.entry i x)⁻¹).valᵀ ⊗ₖ (B.entry j x).val)ᵀ *ᵥ _ = _
  rw [← kroneckerMap_transpose,transpose_transpose,kronecker_mulVec_vec,B.piece_adjoint,
    map_inv,map_inv,inv_inv,transpose_mul,transpose_mul,Matrix.mul_assoc]

theorem dual_matrix (x : B.Levi) (X : B.band 1) :
    (B.dualAction x)ᵀ *ᵥ B.vector X = B.vector (B.adjoint x⁻¹ X) := by
  change (blockDiagonal' (fun a : B.Pairs ↦ B.pairAction a.val.1 a.val.2 x))ᵀ *ᵥ _ = _
  rw [blockDiagonal'_transpose]
  funext ⟨a,k⟩
  rw [mulVec,dotProduct,Fintype.sum_sigma,Finset.sum_eq_single a]
  · simp only [blockDiagonal'_apply_eq]
    exact congrFun (B.pair_transpose x X a.val.1 a.val.2) k
  · intro b _ h
    apply Finset.sum_eq_zero
    intro l _
    rw [blockDiagonal'_apply_ne _ _ _ h.symm,zero_mul]
  · simp

theorem contragredient (x : B.Levi) (Z : B.DualAxes → ℂ) (X : B.band 1) :
    B.pairing (B.dualAction x *ᵥ Z) X = B.pairing Z (B.adjoint x⁻¹ X) := by
  rw [B.pairing_apply,B.pairing_apply,← B.dual_matrix,dotProduct_transpose_mulVec,
    dotProduct_comm]

end Blocks

end BMSZ.Theory.GoodUnitary.Fair
