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

/-- Both parts are closed when the ambient space is Hausdorff. -/
theorem central_part_closed [T1Space E] (b : Bool) : IsClosed (centralPart π b : Set E) := by
  cases b with
  | false => exact (Deck.projection π).isClosed_ker
  | true => exact Deck.closed d π

end BMSZ.Theory.LeviExtension
