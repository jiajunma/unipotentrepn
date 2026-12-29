import CombUnipotent.Homogeneous.AdmissibleTransport

/-! # Reflecting isomorphisms from pullbacks and identifying equal fibres -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}

  {C : ∀ i, CoordAlg ℂ (G ⧸ U i)}

namespace Bundle

variable {E F : Bundle U r C} (q : OrbitFamily U r C)

def Isomorphic (E F : Bundle U r C) : Prop :=
  ∃ (f : E.Hom F) (g : F.Hom E), g.comp f = Hom.id E ∧ f.comp g = Hom.id F

theorem Isomorphic.bijective (h : E.Isomorphic F) :
    ∃ f : E.Hom F, Function.Bijective (f.app E.basepoint) := by
  obtain ⟨f,g,hf,hg⟩ := h
  have he : g.app F.basepoint ∘ₗ f.app E.basepoint = LinearMap.id := by
    rw [← Hom.comp_base,hf]
    rfl
  have he' : f.app E.basepoint ∘ₗ g.app F.basepoint = LinearMap.id := by
    rw [← Hom.comp_base,hg]
    rfl
  exact ⟨f,Function.LeftInverse.injective (g := g.app F.basepoint) (LinearMap.congr_fun he),
    Function.RightInverse.surjective (g := g.app F.basepoint) (LinearMap.congr_fun he')⟩

theorem isomorphic_pullback (E F : Bundle U r C) :
    E.Isomorphic F ↔
      ∃ (f : Datum.Hom (E.pullback q) (F.pullback q)) (g : Datum.Hom (F.pullback q) (E.pullback q)),
        g.comp f = Datum.Hom.id _ ∧ f.comp g = Datum.Hom.id _ := by
  constructor
  · rintro ⟨f,g,h₁,h₂⟩
    exact ⟨f.pull q,g.pull q,by rw [← pull_comp,h₁,pull_id],by rw [← pull_comp,h₂,pull_id]⟩
  rintro ⟨f,g,h₁,h₂⟩
  obtain ⟨f,rfl⟩ := (pullEquiv q E F).surjective f
  obtain ⟨g,rfl⟩ := (pullEquiv q F E).surjective g
  refine ⟨f,g,(pullEquiv q E E).injective ?_,(pullEquiv q F F).injective ?_⟩
  · rw [pullEquiv_apply,pullEquiv_apply,pull_comp,pull_id]
    exact h₁
  rw [pullEquiv_apply,pullEquiv_apply,pull_comp,pull_id]
  exact h₂

theorem isomorphic_of_fibre_eq (h : E.fibre q = F.fibre q) : E.Isomorphic F := by
  have he : E.pullback q = F.pullback q := by rw [pullback,pullback,h]
  rw [isomorphic_pullback q,he]
  exact ⟨Datum.Hom.id _,Datum.Hom.id _,Datum.Hom.ext fun _ _ ↦ rfl,Datum.Hom.ext fun _ _ ↦ rfl⟩

end Bundle

end BMSZ.Homogeneous
