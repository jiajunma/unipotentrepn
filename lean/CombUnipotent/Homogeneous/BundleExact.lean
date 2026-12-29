import CombUnipotent.Homogeneous.TransportExact
import CombUnipotent.Homogeneous.Sequences

/-! # Fibrewise exact sequences on an orbit and on the group -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}
  {C : ∀ i, CoordAlg ℂ (G ⧸ U i)}

namespace Bundle
variable {E F H J : Bundle U r C}

variable (q : OrbitFamily U r C)

def ShortAt (f : E.Hom F) (g : F.Hom H) (t : E.point) : Prop :=
  LinearShort (f.app t) (g.app (f.target t))

theorem origin_short (f : E.Hom F) (g : F.Hom H) :
    ShortAt f g E.basepoint ↔ LinearShort (f.app E.basepoint) (g.app F.basepoint) := by
  change LinearShort (f.app E.basepoint) (g.app (f.target (E.atCoset 1))) ↔ _
  rw [f.target_coset]
  rfl

theorem short_coset (f : E.Hom F) (g : F.Hom H) (x : G) :
    ShortAt f g E.basepoint ↔ ShortAt f g (E.atCoset x) := by
  rw [origin_short,ShortAt,f.target_coset]
  exact LinearShort.iff_of_equiv (E.action.fromOrigin x) (F.action.fromOrigin x)
    (H.action.fromOrigin x) (f.transport x) (g.transport x)

theorem short_iff (f : E.Hom F) (g : F.Hom H) :
    (∀ y, ShortAt f g y) ↔ ShortAt f g E.basepoint := by
  refine ⟨fun h ↦ h _,fun h y ↦ ?_⟩
  obtain ⟨x,rfl⟩ := E.coset_onto y
  exact (short_coset _ _ x).mp h

theorem short_pullback (f : E.Hom F) (g : F.Hom H) (x : G) :
    Datum.ShortAt (f.pull q) (g.pull q) x ↔ ShortAt f g (E.atCoset x) :=
  (origin_short f g).symm.trans (short_coset _ _ x)

def Exact (E F H : Bundle U r C) : Prop :=
  ∃ (f : E.Hom F) (g : F.Hom H), ∀ t, ShortAt f g t

theorem exact_pullback :
    Exact E F H ↔ Datum.Exact (E.pullback q) (F.pullback q) (H.pullback q) := by
  constructor
  · rintro ⟨f,g,h⟩
    exact ⟨f.pull q,g.pull q,fun x ↦ (short_pullback q f g x).mpr (h _)⟩
  rintro ⟨a,b,h⟩
  obtain ⟨f,rfl⟩ := (pullEquiv q E F).surjective a
  obtain ⟨g,rfl⟩ := (pullEquiv q F H).surjective b
  refine ⟨f,g,fun t ↦ ?_⟩
  obtain ⟨x,rfl⟩ := E.coset_onto t
  exact (short_pullback q f g x).mp (h x)

theorem exact_iff : Exact E F H ↔ Stabilizer.Exact (E.fibre q) (F.fibre q) (H.fibre q) := by
  rw [exact_pullback q,Datum.exact_iff,pullback_fibre,pullback_fibre,pullback_fibre]

end Bundle

end BMSZ.Homogeneous
