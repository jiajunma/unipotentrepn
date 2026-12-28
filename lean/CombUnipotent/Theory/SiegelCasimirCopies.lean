import CombUnipotent.Theory.SiegelCasimirChange

/-! # Decomposing a compact copy using Peter-Weyl multiplicity one -/

noncomputable section

namespace BMSZ.Theory.SiegelCasimir
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelBarrier SiegelSteps
variable {n : ℕ} {b : Bool} {x y : Fin n → ℕ} {i : Fin n}

variable {R : ClassicalGroup} {L : Sections R} {χ : R.native.K →* ℂ}
  {V W U : Submodule ℂ L.X} {f g : Module.End ℂ L.X}

namespace Components
variable (D : Components L χ) {a c : ℂ}

/-- Multiplicity at most one on the connected component, in the
form of uniqueness up to scalar of compact intertwining maps. -/
def Multiplicity : Prop :=
  ∀ V, TypeOf L χ V → ∀ f g : Module.End ℂ L.X, Equivariant L χ f → Equivariant L χ g →
    V.map f ≤ D.primary → V.map g ≤ D.primary → V.map f ≠ ⊥ →
      ∃ c : ℂ, ∀ v ∈ V, g v = c • f v

theorem project (h : D.Multiplicity) (hv : TypeOf L χ V) :
    ∃ U ≤ D.primary, TypeOf L χ U ∧ ∃ a c : ℂ, U.map (D.join a c) = V := by
  let g := D.proj.comp D.swap
  have h₁ : V.map D.proj ≤ D.primary := by
    rintro _ ⟨v,_,rfl⟩
    exact ⟨v,rfl⟩
  have h₂ : V.map g ≤ D.primary := by
    rintro _ ⟨v,_,rfl⟩
    exact ⟨D.swap v,rfl⟩
  by_cases he : V.map D.proj = ⊥
  · have hs (v) (hm : v ∈ V) : D.join 0 1 (g v) = v := by
      have hz : D.proj v ∈ V.map D.proj := ⟨v,hm,rfl⟩
      rw [he,Submodule.mem_bot] at hz
      simpa only [D.value,g,LinearMap.comp_apply,one_smul,zero_smul,zero_add,hz] using D.resolve v
    have hu : (V.map g).map (D.join 0 1) = V := by
      refine le_antisymm ?_ (fun v hm ↦ ⟨_,⟨v,hm,rfl⟩,hs v hm⟩)
      rintro _ ⟨_,⟨v,hm,rfl⟩,rfl⟩
      rwa [hs v hm]
    have hn : V.map g ≠ ⊥ := fun h' ↦ hv.nonzero (by rw [← hu,h',Submodule.map_bot])
    exact ⟨_,h₂,image hv (D.left.comp D.right) hn,0,1,hu⟩
  obtain ⟨c,hc⟩ := h V hv _ _ D.left (D.left.comp D.right) h₁ h₂ he
  have hs (v) (hm : v ∈ V) : D.join 1 c (D.proj v) = v := by
    have ht := D.resolve v
    rw [show D.proj (D.swap v) = c • D.proj v from hc v hm,map_smul] at ht
    simpa only [D.value,one_smul] using ht
  refine ⟨_,h₁,image hv D.left he,1,c,le_antisymm ?_ (fun v hm ↦ ⟨_,⟨v,hm,rfl⟩,hs v hm⟩)⟩
  rintro _ ⟨_,⟨v,hm,rfl⟩,rfl⟩
  rwa [hs v hm]

end Components

end BMSZ.Theory.SiegelCasimir
