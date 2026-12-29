import CombUnipotent.Homogeneous.InvariantFibre

/-! # Equivariant subbundles and the corresponding invariant subspaces -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}
  {C : ∀ i, CoordAlg ℂ (G ⧸ U i)}

namespace Bundle
variable {E F H J : Bundle U r C}

namespace Hom

def Injective (f : E.Hom F) : Prop := ∀ t, Function.Injective (f.app t)
def Surjective (f : E.Hom F) : Prop := ∀ t, Function.Surjective (f.app t)
def Zero (f : E.Hom F) : Prop := ∀ t, f.app t = 0

theorem injective_iff (f : E.Hom F) : f.Injective ↔ Function.Injective (f.app E.basepoint) := by
  refine ⟨fun h ↦ h _,fun h t u v he ↦ ?_⟩
  obtain ⟨x,rfl⟩ := E.coset_onto t
  obtain ⟨u,rfl⟩ := E.fibre_onto x u
  obtain ⟨v,rfl⟩ := E.fibre_onto x v
  rw [f.transport,f.transport] at he
  exact congrArg _ (h (F.fibre_inj x he))

theorem surjective_iff (f : E.Hom F) :
    f.Surjective ↔ Function.Surjective (f.app E.basepoint) := by
  refine ⟨fun h ↦ h _,fun h t v ↦ ?_⟩
  obtain ⟨x,rfl⟩ := E.coset_onto t
  obtain ⟨v,rfl⟩ := F.fibre_onto x v
  obtain ⟨u,rfl⟩ := h v
  exact ⟨_,f.transport x u⟩

theorem zero_iff (f : E.Hom F) : f.Zero ↔ f.app E.basepoint = 0 := by
  refine ⟨fun h ↦ h _,fun h t ↦ ?_⟩
  obtain ⟨x,rfl⟩ := E.coset_onto t
  apply LinearMap.ext
  intro v
  obtain ⟨v,rfl⟩ := E.fibre_onto x v
  rw [f.transport,h]
  exact map_zero _

theorem invariant_range (f : E.Hom F) :
    InvariantFibre F.action.isotropy (range (f.app E.basepoint)) := by
  rintro u _ ⟨v,rfl⟩
  have hu : u.val ∈ U E.base := by rw [f.same]; exact u.property
  have h : E.atCoset u.val = E.basepoint :=
    (E.base_transport u.val).symm.trans (stabilizer_fixes (⟨_,hu⟩ : U E.base))
  refine ⟨E.action.act u.val E.basepoint v,?_⟩
  have he := f.transport u.val v
  rw [h] at he
  exact he

end Hom

/-- Every equivariant algebraic subbundle is zero or the whole bundle. -/
def Simple (F : Bundle U r C) : Prop :=
  Nontrivial F.space ∧ ∀ (E : Bundle U r C) (f : E.Hom F), f.Injective → f.Zero ∨ f.Surjective

end Bundle

end BMSZ.Homogeneous
