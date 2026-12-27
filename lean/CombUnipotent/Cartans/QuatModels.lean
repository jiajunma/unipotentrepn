import CombUnipotent.Cartans.QuatCoordinates

/-! # Integral coordinates of the quaternionic source rows -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Orbit Symbols Continuation Diagonal
variable {xs : DualPart} {p q : ℕ}

namespace CShape
variable (h : DualOrbit xs (root .Cstar)) (i : Branch)

abbrev Shapes (h : DualOrbit xs (root .Cstar)) (p q : ℕ) :=
  CShape (half h) (AxisG xs .Cstar) p q

def incl : integralPair xs .Cstar →* Cross (Letters (half h)) (AxisG xs .Cstar) :=
  ((even _).subtype.comp
    (halfEquiv (P := Bad.half (badDiagram h) true) (left_rank h) rfl
      (changed xs .Cstar i)).toMonoidHom).prodMap (factorGroup _).subtype

theorem incl_inj : Function.Injective (incl h i) :=
  prod_inj (Subtype.val_injective.comp
    (halfEquiv (P := Bad.half (badDiagram h) true) (left_rank h) rfl
      (changed xs .Cstar i)).injective) Subtype.val_injective

def model (x : Shapes h p q) : Row (integralPair xs .Cstar) where
  W := Full (half h) x.t x.s x.r
  incl := x.ambient.toMonoidHom.comp (incl h i)
  line := lineC _ _ _ _

theorem model_eq (x : Shapes h p q) :
    modelRow h i (p-2*half h,q-2*half h) x.row = some (model h i x) := by
  change symplecticRow (P := Bad.half (badDiagram h) true) (left_rank h) rfl
    (changed xs .Cstar i) (d := Gpart xs .Cstar) rfl (cSource x.t x.s x.r)
      (inducing_inj _ _ _) = _
  have he : (Gpart xs .Cstar).S.rank = (cSource x.t x.s x.r).rank := x.rank.symm
  unfold symplecticRow
  erw [dite_eq_left he]
  rfl

end CShape

namespace DShape
variable (h : DualOrbit xs (root .Dstar)) (i : Branch)

abbrev Shapes (h : DualOrbit xs (root .Dstar)) :=
  DShape (half h) (AxisG xs .Dstar)

def incl : integralPair xs .Dstar →* Wreath.joint (Letters (half h)) (AxisG xs .Dstar) :=
  (bothEven _ _).comp ((halfEquiv (P := Bad.half (badDiagram h) true) (left_rank h) rfl
    (changed xs .Dstar i)).prodCongr (parityEquiv (c := Gpart xs .Dstar) rfl)).toMonoidHom

theorem incl_inj : Function.Injective (incl h i) :=
  both_injective.comp ((halfEquiv (P := Bad.half (badDiagram h) true) (left_rank h) rfl
    (changed xs .Dstar i)).prodCongr (parityEquiv (c := Gpart xs .Dstar) rfl)).injective

def model (x : Shapes h) : Row (integralPair xs .Dstar) where
  W := Joint (half h) x.t x.k
  incl := x.ambient.toMonoidHom.comp (incl h i)
  line := lineD _ _ _

theorem model_eq (x : Shapes h) :
    modelRow h i (signature xs .Dstar) x.row = some (model h i x) := by
  change orthogonalRow (P := Bad.half (badDiagram h) true) (left_rank h) rfl
    (changed xs .Dstar i) (d := Gpart xs .Dstar) rfl x.t x.k = _
  have he : (Gpart xs .Dstar).S.rank = (dSource x.t x.k).rank := x.rank.symm
  unfold orthogonalRow
  erw [dite_eq_left he]
  rfl

end DShape

end BMSZ.Counting.CartanQ
