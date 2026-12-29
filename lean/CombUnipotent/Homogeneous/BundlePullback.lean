import CombUnipotent.Homogeneous.AutomaticRegular

/-! # The pullback and its descent maps in the equivariant trivialization -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}
  {C : ∀ i, CoordAlg ℂ (G ⧸ U i)}

namespace Bundle
variable {E F H J : Bundle U r C}

variable (q : OrbitFamily U r C)

/-- The coordinates on the pullback are transport from the origin.
The next two identities determine both of its structure maps. -/
def pullback (E : Bundle U r C) : Datum U r := associated (E.fibre q)

theorem pullback_fibre (E : Bundle U r C) : (E.pullback q).fibre = E.fibre q :=
  fibre_associated _

theorem pullback_move (E : Bundle U r C) (x z : G) (v : E.space) :
    E.action.act (z*x⁻¹) (E.atCoset x) (E.action.act x E.basepoint v) =
      E.action.act z E.basepoint ((E.pullback q).move x z v) := by
  rw [← E.acts,inv_mul_cancel_right]
  rfl

theorem pullback_glue (E : Bundle U r C) (x : G) (u : U E.base) (v : E.space) :
    E.action.act (x*u.val) E.basepoint v =
      E.action.act x E.basepoint ((E.pullback q).glue x u v) := by
  have he : E.atCoset u.val = E.basepoint :=
    (E.base_transport u.val).symm.trans (stabilizer_fixes u)
  rw [E.acts,he]
  rfl

theorem isotropy_at (E : Bundle U r C) (u : U E.base) (v : E.space) :
    (E.pullback q).act u v = E.action.act u.val E.basepoint v := rfl

/-- Evaluation of an equivariant map is a full stabilizer intertwiner. -/
def Hom.evaluate (f : E.Hom F) : Datum.Intertwiner (E.pullback q) (F.pullback q) where
  same := f.same
  map := f.app E.basepoint
  comm u hu _ v := by
    have he : E.atCoset u = E.basepoint :=
      (E.base_transport u).symm.trans (stabilizer_fixes (⟨u,hu⟩ : U E.base))
    have h := f.transport u v
    rw [he] at h
    exact h

def Hom.pull (f : E.Hom F) : Datum.Hom (E.pullback q) (F.pullback q) :=
  (f.evaluate q).extend

theorem Hom.pull_apply (f : E.Hom F) (x : G) (v : E.space) :
    (f.pull q).app x v = f.app E.basepoint v := rfl

theorem Hom.pull_at (f : E.Hom F) (x : G) (v : E.space) :
    F.action.act x F.basepoint ((f.pull q).app x v) =
      f.app (E.atCoset x) (E.action.act x E.basepoint v) :=
  (f.transport x v).symm

end Bundle

end BMSZ.Homogeneous
