import CombUnipotent.Homogeneous.Associated

/-! # Full faithfulness of evaluation on polynomial descent data -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}

namespace Datum
variable {A B C : Datum U r}

theorem inverse_gauge (A : Datum U r) (g : G) (u : U A.base) (x : A.space) :
    A.move g 1 (A.glue g u x) = A.act u (A.move (g*u.val) 1 x) := by
  have h := congrArg (A.move g 1) (A.gauge g u (A.move (g*u.val) 1 x))
  rwa [A.move_comp,A.move_self,A.move_comp,A.move_self] at h

/-- Conjugating the morphism by transport gives a polynomial family. -/
def Intertwiner.extend (f : Intertwiner A B) : Hom A B where
  same := f.same
  app g := B.move 1 g ∘ₗ f.map ∘ₗ A.move g 1
  regular := (B.move_from 1).comp ((Family.constant f.map).comp (A.move_to 1))
  moves g k x := by simp only [comp_apply,A.move_comp,B.move_comp]
  glues g u ha hb x := by
    simp only [comp_apply,A.inverse_gauge,f.comm u ha hb]
    exact (B.gauge g ⟨u,hb⟩ _).symm

theorem Intertwiner.atOne_extend (f : Intertwiner A B) : f.extend.atOne = f := by
  apply Intertwiner.ext
  intro x
  change B.move 1 1 (f.map (A.move 1 1 x)) = _
  rw [A.move_self,B.move_self]

theorem Hom.extend_atOne (f : Hom A B) : f.atOne.extend = f := by
  apply Hom.ext
  intro g x
  change B.move 1 g (f.app 1 (A.move g 1 x)) = _
  rw [f.moves,B.move_comp,B.move_self]

def evaluation (A B : Datum U r) : Hom A B ≃ Intertwiner A B where
  toFun := Hom.atOne
  invFun := Intertwiner.extend
  left_inv := Hom.extend_atOne
  right_inv := Intertwiner.atOne_extend

theorem Hom.determined (f g : Hom A B) (h : f.app 1 = g.app 1) : f = g :=
  (evaluation A B).injective (Intertwiner.ext (LinearMap.congr_fun h))

def trivialize (A : Datum U r) : Hom A (associated A.fibre) where
  same := rfl
  app g := A.move g 1
  regular := A.move_to 1
  moves g k x := A.move_comp g k 1 x
  glues g u ha _ x := A.inverse_gauge g ⟨u,ha⟩ x

def restore (A : Datum U r) : Hom (associated A.fibre) A where
  same := rfl
  app g := A.move 1 g
  regular := A.move_from 1
  moves g k x := (A.move_comp 1 g k x).symm
  glues g u _ hb x := (A.gauge g ⟨u,hb⟩ x).symm

theorem restore_trivialize (A : Datum U r) :
    A.restore.comp A.trivialize = Hom.id A :=
  Hom.ext fun g x ↦ (A.move_comp g 1 g x).trans (A.move_self _ _)

theorem trivialize_restore (A : Datum U r) :
    A.trivialize.comp A.restore = Hom.id (associated A.fibre) :=
  Hom.ext fun g x ↦ (A.move_comp 1 g 1 x).trans (A.move_self _ _)

theorem natural (f : Hom A B) (g : G) (x : A.space) :
    B.trivialize.app g (f.app g x) = f.app 1 (A.trivialize.app g x) :=
  (f.moves g 1 x).symm

end Datum

end BMSZ.Homogeneous
