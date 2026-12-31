import CombUnipotent.Analysis.NativeRallisDeckComplement

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.Orbit BMSZ.Analysis BMSZ.Analysis.SectionTen
open StarExact QuotientDual InductionStep ClassicalGroup.RallisRange
open Moment Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {A : ClassicalGroup}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  (π : A.G →* (E →L[ℂ] E))

/-- The two closed central summands in a Hausdorff space.
The positive part has index false and the genuine part has index true. -/
def centralPart : Bool → Submodule ℂ E
  | false => (Deck.projection π).ker
  | true => Deck.space π

end BMSZ.Theory.LeviExtension
