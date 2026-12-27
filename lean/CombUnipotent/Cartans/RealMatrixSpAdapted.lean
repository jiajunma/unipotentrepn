import CombUnipotent.Cartans.RealMatrixSpConjugation

/-! # Adapted isometries from the original space to the standard Cartan space -/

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

theorem conjugate (x : X.Index) :
    C.J (X.v x) = X.data.j x • X.v (X.data.bar x) := by
  rcases x with ⟨i,_|_⟩
  · exact X.conjugate_seed i
  · have hk : X.data.k (i,false) = 1 := rfl
    change C.J (K C (X.v (i,false))) =
      X.data.j (X.data.pair (i,false)) • X.v (X.data.bar (X.data.pair (i,false)))
    rw [← K_J,X.conjugate_seed]
    have he (c : ℂ) (v : V) : K C (c • v) = conj c • K C v := by
      rw [K,map_smul,map_smulₛₗ]; rfl
    rw [he,X.partner,smul_smul,← X.data.jk,hk,one_mul,X.data.commute]

def frame : Frame C X.data where
  b := X.basis
  he := rfl
  hd := rfl
  h x y := by rw [X.basis_eq,X.basis_eq,X.orthogonal]
  J x := by rw [X.basis_eq,X.basis_eq,X.conjugate]
  K x := by rw [X.basis_eq,X.basis_eq,X.partner]

def iso : Isometry C X.data.space := X.frame.iso

theorem signature : C.gradingSignature = X.data.space.gradingSignature :=
  X.frame.signature

theorem eigen_letter (x : X.Index) :
    R.op (X.iso.map.symm (FormData.letter x)) =
      (X.axes x).val • X.iso.map.symm (FormData.letter x) := by
  have h : X.iso.map.symm (FormData.letter x) = X.v x := by
    apply X.iso.map.injective
    rw [X.iso.map.apply_symm_apply]
    change _ = X.frame.coords _
    rw [← X.basis_eq]
    exact (X.frame.coords_self x).symm
  rw [h]
  exact HasEigenvector.apply_eq_smul (X.eigen x)

end Layout

end Element

end BMSZ.Counting.RealMatrix.Regular
