import CombUnipotent.Analysis.NativeRallisDeckComplement

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.Orbit BMSZ.Analysis BMSZ.Analysis.SectionTen
open StarExact QuotientDual InductionStep ClassicalGroup.RallisRange
open Moment Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  (π : A.G →* (E →L[ℂ] E))

variable {F : Layers A.V E}

/-- Both projections commute with the differentiated action of a good filtration. -/
theorem central_coordinate [SeparatingDual ℂ E]
    (hF : Layers.Good (A.native.paths d.finite) A.native.K.subtype π F)
    (a : Coordinate A.V) (x : E) :
    Deck.projection π (F.act a x) = F.act a (Deck.projection π x) ∧
      F.act a x - Deck.projection π (F.act a x) = F.act a (x - Deck.projection π x) := by
  obtain ⟨D, hD⟩ := hF.differential
  have hp : Deck.projection π (F.act a x) =
      F.act a (Deck.projection π x) := by
    rw [← hD]
    exact D.intertwines_act (Deck.projection π) (Deck.equivariant d π) D a x
  refine ⟨hp, ?_⟩
  rw [hp, ← map_sub]

end BMSZ.Theory.LeviExtension
