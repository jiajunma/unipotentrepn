import CombUnipotent.AC.ReesPartsStable
import CombUnipotent.Analysis.StarCompactSubspace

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

/-- The original representation restricted to a central summand. -/
def centralAction (b : Bool) :
    A.G →* (centralPart π b →L[ℂ] centralPart π b) :=
  StarExact.restricted π (centralPart π b) (central_part_stable d π b)

end BMSZ.Theory.LeviExtension
