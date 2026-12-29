import CombUnipotent.Homogeneous.Datum

/-! # The associated bundle and equivariant morphisms on the pullback -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}

def associated (A : Stabilizer.Entry U r) : Datum U r where
  base := A.base
  n := A.n
  move _ _ := LinearMap.id
  glue _ u := A.action u
  move_self _ _ := rfl
  move_comp _ _ _ _ := rfl
  glue_one _ x := by rw [map_one]; rfl
  glue_mul _ u v x := by rw [map_mul]; rfl
  square _ _ _ _ := rfl
  regularMove := Family.constant _
  regularGlue := by
    have hp : Family (fun u : U A.base ↦ r u.val) (fun u ↦ A.action u) := A.regular
    refine hp.pull Prod.snd ?_
    exact fun i ↦ Poly.coord (r := pairCoords r (fun u : U A.base ↦ r u.val)) (Sum.inr i)

theorem fibre_associated (A : Stabilizer.Entry U r) : (associated A).fibre = A := by
  rcases A with ⟨i,n,a,ha⟩
  have he : (associated (Stabilizer.Entry.mk i n a ha)).act = a := by
    ext u x
    rfl
  simp only [Datum.fibre,he]
  rfl

namespace Datum
variable {A B C : Datum U r}

/-- Morphisms on the whole equivariant pullback, respecting both actions. -/
structure Hom (A B : Datum U r) where
  same : A.base = B.base
  app : G → A.space →ₗ[ℂ] B.space
  regular : Family r app
  moves : ∀ g k x, app k (A.move g k x) = B.move g k (app g x)
  glues : ∀ g u ha hb x, app g (A.glue g ⟨u,ha⟩ x) = B.glue g ⟨u,hb⟩ (app (g*u) x)

structure Intertwiner (A B : Datum U r) where
  same : A.base = B.base
  map : A.space →ₗ[ℂ] B.space
  comm : ∀ u ha hb x, map (A.act ⟨u,ha⟩ x) = B.act ⟨u,hb⟩ (map x)

theorem Hom.ext {f g : Hom A B} (h : ∀ a x, f.app a x = g.app a x) : f = g := by
  have he : f.app = g.app := funext fun a ↦ LinearMap.ext (h a)
  cases f; cases g; congr

theorem Intertwiner.ext {f g : Intertwiner A B} (h : ∀ x, f.map x = g.map x) : f = g := by
  have he : f.map = g.map := LinearMap.ext h
  cases f; cases g; congr

def Hom.id (A : Datum U r) : Hom A A where
  same := rfl
  app _ := LinearMap.id
  regular := Family.constant _
  moves _ _ _ := rfl
  glues _ _ _ _ _ := rfl

def Hom.comp (g : Hom B C) (f : Hom A B) : Hom A C where
  same := f.same.trans g.same
  app a := g.app a ∘ₗ f.app a
  regular := g.regular.comp f.regular
  moves a b x := by simp only [comp_apply,f.moves,g.moves]
  glues a u ha hc x := by
    have hb : u ∈ U B.base := f.same ▸ ha
    simp only [comp_apply,f.glues a u ha hb,g.glues a u hb hc]

def Hom.atOne (f : Hom A B) : Intertwiner A B where
  same := f.same
  map := f.app 1
  comm u ha hb x := by
    change f.app 1 (A.glue 1 ⟨u,ha⟩ (A.move 1 u x)) = B.glue 1 ⟨u,hb⟩ (B.move 1 u (f.app 1 x))
    rw [f.glues _ _ ha hb,one_mul,f.moves]

end Datum

end BMSZ.Homogeneous
