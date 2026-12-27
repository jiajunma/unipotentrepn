import CombUnipotent.Cartans.RealMatrixSpSeeds

/-! # A complete orthonormal basis with normalized partner operators -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open Regular Standard Sum
variable {C : ClassicalSpace V}
namespace Element
variable (R : Element C)

open Lines
namespace Layout
variable {R : Element C} (X : R.Layout)

def v (x : X.Index) : V := if x.2 then K C (X.seed x.1) else X.seed x.1

theorem unit (x : X.Index) : C.h (X.v x) (X.v x) = 1 := by
  rw [v]
  split
  · rw [h_K,X.seed_unit,map_one]
  · exact X.seed_unit _

theorem eigen (x : X.Index) : R.op.HasEigenvector (X.axes x).val (X.v x) := by
  rcases x with ⟨i,_|_⟩
  · exact X.seed_eigen i
  · refine ⟨mem_eigenspace_iff.mpr ?_,K_ne (X.seed_eigen i).2⟩
    change R.op (K C (X.seed i)) = (X.axes (Paired.swap _ (i,false))).val • _
    rw [X.pair,R.partner_val]
    exact R.K_weight (X.seed_eigen i)

theorem orthogonal (x y : X.Index) :
    C.h (X.v x) (X.v y) = if x = y then 1 else 0 := by
  split
  · next h => rw [h,X.unit]
  · next h => exact R.orthogonal (X.eigen _) (X.eigen _) (Subtype.val_injective.ne
      (X.axes.injective.ne h))

theorem partner (x : X.Index) : K C (X.v x) = X.data.k x • X.v (X.data.pair x) := by
  rcases x with ⟨i,_|_⟩
  · exact (one_smul ℂ (K C (X.seed i))).symm
  · exact K_sq _

theorem independent : LinearIndependent ℂ X.v :=
  R.op.eigenvectors_linearIndependent' _ (Subtype.val_injective.comp X.axes.injective) X.v X.eigen

theorem dim : Fintype.card X.Index = finrank ℂ V :=
  (Fintype.card_congr X.axes).trans (count R.simple)

def basis : Basis X.Index ℂ V :=
  basisOfLinearIndependentOfCardEqFinrank' X.v X.independent X.dim

theorem basis_eq (x : X.Index) : X.basis x = X.v x :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' X.v X.independent X.dim) _

end Layout

end Element

end BMSZ.Counting.RealMatrix.Regular
