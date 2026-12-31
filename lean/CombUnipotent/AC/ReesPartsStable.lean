import CombUnipotent.AC.ReesPartsSpace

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

include d

/-- Both central summands are invariant under the whole covering group. -/
theorem central_part_stable (b : Bool) (g : A.G) (x : E) (hx : x ∈ centralPart π b) :
    π g x ∈ centralPart π b := by
  cases b with
  | false =>
      change Deck.projection π x = 0 at hx
      change Deck.projection π (π g x) = 0
      rw [Deck.equivariant d π, hx, map_zero]
  | true =>
      exact Deck.stable d π g x hx

end BMSZ.Theory.LeviExtension
