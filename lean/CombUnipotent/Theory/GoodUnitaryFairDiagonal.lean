import CombUnipotent.Theory.GoodUnitaryFairAxes
import CombUnipotent.Theory.GoodUnitaryFairSigma

/-! # The concrete Levi inside the ordinary unitary group -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open Matrix Covariant.Signature

namespace Blocks
variable {pq : Signs} (B : Blocks pq)

/-- Ordinary block embedding in coordinates of signature (p,q). -/
def matrix (x : B.Levi) : Sq (Full pq) :=
  (blockDiagonal' (fun i ↦ (B.entry i x).val)).submatrix B.order.symm B.order.symm

theorem matrix_one : B.matrix 1 = 1 := by
  simp only [matrix,map_one,Units.val_one]
  rw [show (fun i ↦ (1 : Sq (B.tag i))) = (1 : ∀ i, Sq (B.tag i)) from rfl,
    blockDiagonal'_one,submatrix_one_equiv]

theorem matrix_mul (x y : B.Levi) : B.matrix (x * y) = B.matrix x * B.matrix y := by
  simp only [matrix,map_mul,Units.val_mul,blockDiagonal'_mul,submatrix_mul_equiv]

theorem restricted_action (x : B.Levi) (v : V (Full pq)) (i : B.Index) :
    B.restriction (B.matrix x *ᵥ v) i = (B.entry i x).val *ᵥ B.restriction v i := by
  funext k
  rw [restriction,matrix,submatrix_mulVec_equiv,Function.comp_apply,
    Equiv.symm_apply_apply,mulVec,dotProduct,Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp only [blockDiagonal'_apply,↓reduceDIte,cast_eq]
    rfl
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro l _
    rw [blockDiagonal'_apply_ne _ _ _ hj.symm,zero_mul]
  · simp

theorem matrix_preserves (x : B.Levi) : Covariant.Signature.Unitary (Full pq) (B.matrix x) := by
  intro v w
  rw [B.form_sum,B.form_sum v w]
  apply Finset.sum_congr rfl
  intro i _
  rw [B.restricted_action,B.restricted_action]
  exact form_preserved (x i) _ _

theorem matrix_det (x : B.Levi) : (B.matrix x).det = (B.determinant x : ℂ) := by
  change (B.matrix x).det = (Units.coeHom ℂ) (B.determinant x)
  rw [matrix,det_submatrix_equiv_self,sigma_det,B.determinant_apply,map_prod]
  rfl

def includeLevi : B.Levi →* group (Full pq) where
  toFun x := ⟨(⟨B.matrix x,B.matrix x⁻¹,by rw [← B.matrix_mul,mul_inv_cancel,B.matrix_one],
    by rw [← B.matrix_mul,inv_mul_cancel,B.matrix_one]⟩,1),B.matrix_preserves x,rfl⟩
  map_one' := group_ext B.matrix_one rfl
  map_mul' x y := group_ext (B.matrix_mul x y) (one_mul _).symm

theorem include_matrix (x : B.Levi) :
    projection (Full pq) (B.includeLevi x) = B.matrix x := rfl

theorem include_injective : Function.Injective B.includeLevi := by
  intro x y h
  have hm : B.matrix x = B.matrix y := congrArg (projection (Full pq)) h
  funext i
  refine group_ext ?_ ((phase_eq (x i) : scalar (B.tag i) (x i) = 1).trans
    (phase_eq (y i) : scalar (B.tag i) (y i) = 1).symm)
  ext k l
  have e := congrArg (fun A ↦ A (B.order ⟨i,k⟩) (B.order ⟨i,l⟩)) hm
  change (B.entry i x).val k l = (B.entry i y).val k l
  simpa only [matrix,submatrix_apply,Equiv.symm_apply_apply,blockDiagonal'_apply,↓reduceDIte,
    cast_eq] using e

end Blocks

end BMSZ.Theory.GoodUnitary.Fair
