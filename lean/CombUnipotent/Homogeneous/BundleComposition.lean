import CombUnipotent.Homogeneous.BundleMap

/-! # Composition and uniqueness of equivariant morphisms -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}
  {C : ∀ i, CoordAlg ℂ (G ⧸ U i)}

namespace Bundle
variable {E F H J : Bundle U r C}

namespace Hom

/-- The same orbit point in the indexing convention of the target. -/
def target (_f : E.Hom F) (y : E.point) : F.point := F.atCoset (representative y)

theorem target_coset (f : E.Hom F) (x : G) : f.target (E.atCoset x) = F.atCoset x := by
  apply QuotientGroup.eq.mpr
  rw [← f.same]
  exact QuotientGroup.eq.mp (coset_rep (E.atCoset x))

theorem determined {f g : E.Hom F} (h : f.app E.basepoint = g.app E.basepoint) : f = g := by
  apply Hom.ext
  intro t v
  obtain ⟨x,rfl⟩ := E.coset_onto t
  obtain ⟨w,rfl⟩ := E.fibre_onto x v
  rw [f.transport,g.transport,h]

def comp (g : F.Hom H) (f : E.Hom F) : E.Hom H where
  same := f.same.trans g.same
  app t := g.app (f.target t) ∘ₗ f.app t
  moves a x v := by
    rw [target_coset,target_coset,comp_apply,comp_apply,f.moves,g.moves]

theorem comp_apply_coset (g : F.Hom H) (f : E.Hom F) (x : G) (v : E.space) :
    (g.comp f).app (E.atCoset x) v = g.app (F.atCoset x) (f.app (E.atCoset x) v) := by
  simp only [comp,target_coset,comp_apply]

theorem comp_base (g : F.Hom H) (f : E.Hom F) :
    (g.comp f).app E.basepoint = g.app F.basepoint ∘ₗ f.app E.basepoint :=
  LinearMap.ext (comp_apply_coset g f 1)

theorem id_comp (f : E.Hom F) : (id F).comp f = f := by
  apply determined
  rw [comp_base]
  rfl

theorem comp_id (f : E.Hom F) : f.comp (id E) = f := by
  apply determined
  rw [comp_base]
  rfl

theorem assoc (j : H.Hom J) (g : F.Hom H) (f : E.Hom F) :
    (j.comp g).comp f = j.comp (g.comp f) := by
  apply determined
  simp only [comp_base,LinearMap.comp_assoc]

end Hom
end Bundle

end BMSZ.Homogeneous
