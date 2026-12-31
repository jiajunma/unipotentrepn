import CombUnipotent.AC.ReesPartsLevel
import CombUnipotent.AC.ReesPartsSpace

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.Orbit BMSZ.Analysis BMSZ.Analysis.SectionTen
open StarExact QuotientDual InductionStep
open Moment Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  (π : A.G →* (E →L[ℂ] E))

/-- Every good filtration splits degree by degree along the central summands. -/
theorem central_filtered {F : Layers A.V E}
    (hF : Layers.Good (A.native.paths d.finite) A.native.K.subtype π F) (n : ℕ) :
    F.space n = (F.space n ⊓ centralPart π false) ⊔ (F.space n ⊓ centralPart π true) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hp, hdiff⟩ := central_piece d π hF n x hx
    have hker : x - ClassicalGroup.RallisRange.Deck.projection π x ∈
        centralPart π false := by
      change ClassicalGroup.RallisRange.Deck.projection π
        (x - ClassicalGroup.RallisRange.Deck.projection π x) = 0
      simp only [map_sub, ClassicalGroup.RallisRange.Deck.twice d π x, sub_self]
    have hrange : ClassicalGroup.RallisRange.Deck.projection π x ∈
        centralPart π true := ⟨x, rfl⟩
    have h1 : x - ClassicalGroup.RallisRange.Deck.projection π x ∈
        F.space n ⊓ centralPart π false := ⟨hdiff, hker⟩
    have h2 : ClassicalGroup.RallisRange.Deck.projection π x ∈
        F.space n ⊓ centralPart π true := ⟨hp, hrange⟩
    simpa using Submodule.add_mem_sup h1 h2
  · exact sup_le inf_le_left inf_le_left

end BMSZ.Theory.LeviExtension
