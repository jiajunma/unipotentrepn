import CombUnipotent.Cartans.QuatCShapes
import CombUnipotent.Cartans.QuatDShapes

/-! # All quaternionic Cartan lines in common ambient coordinates -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Diagonal
variable {G V I J K W U : Type} [Group W] [Group U] [Group V] [Fintype I] [Fintype J]
  [Fintype G] {p q u : ℕ}

def Physical.transport {φ : V →* SignedPerm K} {χ : V →* ℂ}
    {L : Line W} (P : Physical I J φ χ L) (e : U ≃* W) :
    Physical I J φ χ (L.along e.symm.toMonoidHom e.symm.injective) where
  into := P.into.comp e.toMonoidHom
  inj := P.inj.comp e.injective
  small := P.small
  square x := by
    change P.into (e (e.symm (L.incl x))) = _
    rw [MulEquiv.apply_symm_apply]
    exact P.square x
  sign := P.sign

def jointEquiv (B : Type) [Fintype B] [Fintype K] (e : G ≃ K) :
    Wreath.joint B G ≃* Wreath.joint B K where
  toFun x := ⟨(x.val.1,rename e x.val.2),(joint_iff _).mpr
    (((joint_iff _).mp x.property).trans (parity_rename e x.val.2).symm)⟩
  invFun y := ⟨(y.val.1,rename e.symm y.val.2),(joint_iff _).mpr
    (((joint_iff _).mp y.property).trans (parity_rename e.symm y.val.2).symm)⟩
  left_inv x := Subtype.ext (Prod.ext rfl (rename_symm e x.val.2))
  right_inv y := Subtype.ext (Prod.ext rfl (rename_symm e.symm y.val.2))
  map_mul' x y := Subtype.ext (Prod.ext rfl (map_mul (rename e) x.val.2 y.val.2))

namespace CShape
variable (x : CShape u G p q)

def ambient : Cross (Letters u) G ≃* Full u x.t x.s x.r :=
  (MulEquiv.refl _).prodCongr (signedCongr (Fintype.equivOfCardEq x.rank.symm))

def line : Line (Cross (Letters u) G) :=
  (lineC u x.t x.s x.r).along x.ambient.symm.toMonoidHom x.ambient.symm.injective

def physical : Physical (Fin u) (Fin x.t) Roots.blocks (signC x.s x.r) x.line :=
  (physicalC u x.t x.s x.r).transport x.ambient

theorem square (a : x.line.K) : x.line.sign a * x.line.sign a = 1 :=
  x.physical.quadratic signC_sq a

end CShape

namespace DShape
variable (x : DShape u G)

def ambient : Wreath.joint (Letters u) G ≃* Joint u x.t x.k :=
  jointEquiv _ (Fintype.equivOfCardEq x.rank.symm)

def line : Line (Wreath.joint (Letters u) G) :=
  (lineD u x.t x.k).along x.ambient.symm.toMonoidHom x.ambient.symm.injective

def physical : Physical (Fin u) (Fin x.t) (permute (I := Fin x.k)) (ordinary true) x.line :=
  (physicalD u x.t x.k).transport x.ambient

theorem square (a : x.line.K) : x.line.sign a * x.line.sign a = 1 :=
  x.physical.quadratic (ordinary_sq true) a

end DShape

end BMSZ.Counting.CartanQ
