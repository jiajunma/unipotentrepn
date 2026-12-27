import CombUnipotent.Cartans.FamilyTransport

/-! # Geometric Cartan data before choosing orbit representatives -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open Orbit Symbols Continuation
open scoped Classical

namespace OrbitTable
variable {G : Type} [Group G] (T : OrbitTable G)

/-- Retain the full cross action on the set of parameters. -/
def fullRow (c : T.C) : Row T.ambient where
  W := T.ambient
  incl := MonoidHom.id _
  line := (T.row c).line

abbrev Space := PointsOf T.fullRow

def start (c : T.C) : T.Space := ⟨c,(T.row c).line.origin⟩

/-- Classical coordinate input at the level of Definition 4.2.
Identify points and the action of the full cross group. The imaginary
sign of (4.6) is required only at a fixed point. There is no chosen
matching of orbits, stabilizers or source rows. -/
structure Geometry (T U : OrbitTable G) where
  cross : T.ambient ≃* U.ambient
  integral (g : G) : cross (T.incl g) = U.incl g
  frame : T.Space ≃ U.Space
  action (g : T.ambient) (x : T.Space) :
    frame (PointsOf.move T.fullRow g x) = PointsOf.move U.fullRow (cross g) (frame x)
  imaginary (g : T.ambient) (x : T.Space) (a : T.stab x.1) (b : U.stab (frame x).1) :
    (T.row x.1).line.Returns x.2 g a →
    (U.row (frame x).1).line.Returns (frame x).2 (cross g) b →
      T.sign x.1 a = U.sign (frame x).1 b

namespace Geometry
variable {T U : OrbitTable G} (E : T.Geometry U)

def refl (T : OrbitTable G) : T.Geometry T where
  cross := MulEquiv.refl _
  integral _ := rfl
  frame := Equiv.refl _
  action _ _ := rfl
  imaginary _ x _ _ ha hb :=
    ((T.row x.1).line.weight_fixed ha).symm.trans ((T.row x.1).line.weight_fixed hb)

theorem move_fixed (g : T.ambient) (x : T.Space) :
    (T.row x.1).line.move g x.2 = x.2 ↔
      (U.row (E.frame x).1).line.move (E.cross g) (E.frame x).2 = (E.frame x).2 := by
  constructor
  · intro hx
    have he : PointsOf.move T.fullRow g x = x := congrArg (Sigma.mk x.1) hx
    exact eq_of_heq (Sigma.mk.inj ((E.action g x).symm.trans (congrArg E.frame he))).2
  · intro hx
    have he : PointsOf.move U.fullRow (E.cross g) (E.frame x) = E.frame x :=
      congrArg (Sigma.mk _) hx
    exact eq_of_heq (Sigma.mk.inj (E.frame.injective ((E.action g x).trans he))).2

def signed : SignedChange E.cross T.fullRow U.fullRow where
  equiv := E.frame
  action := E.action
  value g x := by
    let A := (T.row x.1).line
    let B := (U.row (E.frame x).1).line
    change A.weight x.2 g = B.weight (E.frame x).2 (E.cross g)
    by_cases hx : A.move g x.2 = x.2
    · obtain ⟨a,ha⟩ := (A.fixed _ _).mp hx
      obtain ⟨b,hb⟩ := (B.fixed _ _).mp ((E.move_fixed g x).mp hx)
      rw [A.weight_fixed ha,B.weight_fixed hb]
      exact E.imaginary g x a b ha hb
    · rw [A.weight_moved hx,B.weight_moved (mt (E.move_fixed g x).mpr hx)]

end Geometry

end OrbitTable

namespace SignedChange
variable {G H I J : Type} [Group G] [Group H] {e : G ≃* H} {V : I → Row G} {U : J → Row H}
  (D : SignedChange e V U)

def inverse : SignedChange e.symm U V where
  equiv := D.equiv.symm
  action g x := by
    apply D.equiv.injective
    rw [apply_symm_apply,D.action,MulEquiv.apply_symm_apply,apply_symm_apply]
  value g x := by
    rw [D.value,MulEquiv.apply_symm_apply,apply_symm_apply]

theorem owner_at (h : ∀ i, Function.Surjective (V i).incl) (x : PointsOf V) :
    (D.equiv x).1 = D.owner x.1 := by
  obtain ⟨i,u⟩ := x
  obtain ⟨g,hg⟩ := h i u.out
  have he := D.move_base i g
  rw [hg] at he
  erw [show (QuotientGroup.mk u.out : (V i).line.Points) = u from Quotient.out_eq u] at he
  have hw := congrArg Sigma.fst he
  exact hw

/-- Surjectivity onto both ambient groups is essential. This conclusion
is generally false after restriction to the integral subgroup. -/
def owners (hV : ∀ i, Function.Surjective (V i).incl)
    (hU : ∀ j, Function.Surjective (U j).incl) : I ≃ J where
  toFun := D.owner
  invFun := D.inverse.owner
  left_inv i := (D.inverse.owner_at hU (D.start i)).symm.trans
    (congrArg Sigma.fst (D.equiv.symm_apply_apply ⟨i,(V i).line.origin⟩))
  right_inv j := (D.owner_at hV (D.inverse.start j)).symm.trans
    (congrArg Sigma.fst (D.equiv.apply_symm_apply ⟨j,(U j).line.origin⟩))

end SignedChange

end BMSZ.Counting.Cartans
