import CombUnipotent.Cartans.FamilyStabilizers
import CombUnipotent.Cartans.FamilyLines

/-! # Assembling the signed real parameter set from changes of representative -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit
variable {G : Type} [Group G] {T U V : OrbitTable G}

/-- A comparison before restriction, including the conjugacy of the
two stabilizers in the full cross group. -/
structure FullChange (T U : OrbitTable G) where
  cross : T.ambient ≃* U.ambient
  integral (g : G) : cross (T.incl g) = U.incl g
  index : T.C ≃ U.C
  compare (c : T.C) : InducingChange cross (onSubgroup (T.stab c) (T.sign c))
    (onSubgroup (U.stab (index c)) (U.sign (index c)))

namespace FullChange
variable (D : FullChange T U)

def row (c : T.C) : RowChange D.cross (T.fullRow c) (U.fullRow (D.index c)) where
  ambient := D.cross
  integral _ := rfl
  base := (D.compare c).base
  small := (D.compare c).small
  square := (D.compare c).square
  sign := (D.compare c).sign

def component (c : T.C) : (T.fullRow c).line.Points ≃ (U.fullRow (D.index c)).line.Points :=
  let f : (T.fullRow c).line.Points ≃ (Σ _ : Unit, (T.fullRow c).line.Points) :=
    ⟨fun x ↦ ⟨(),x⟩,fun y ↦ y.2,fun _ ↦ rfl,fun _ ↦ rfl⟩
  f.trans (D.row c).one.matching.equiv

def geometry : T.Geometry U where
  cross := D.cross
  integral := D.integral
  frame := Equiv.sigmaCongr D.index D.component
  action g x := congrArg (Sigma.mk (D.index x.1)) ((D.row x.1).one.matching.action () x.2 g)
  imaginary g x a b ha hb := (D.row x.1).one.matching.sign () x.2 g a b ha hb

end FullChange

namespace OrbitTable.Geometry

def trans (E : T.Geometry U) (F : U.Geometry V) : T.Geometry V where
  cross := E.cross.trans F.cross
  integral g := by rw [MulEquiv.trans_apply,E.integral,F.integral]
  frame := E.frame.trans F.frame
  action g x := by rw [trans_apply,E.action,F.action]; rfl
  imaginary g x a b ha hb := by
    have hx := ((T.row x.1).line.fixed x.2 g).mpr ⟨a,ha⟩
    obtain ⟨c,hc⟩ := ((U.row (E.frame x).1).line.fixed _ _).mp ((E.move_fixed g x).mp hx)
    exact (E.imaginary g x a c ha hc).trans (F.imaginary _ _ c b hc hb)

end OrbitTable.Geometry

end BMSZ.Counting.Cartans
