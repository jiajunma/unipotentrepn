import CombUnipotent.AC.ReesPartsAction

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

/-- Restriction to each central part preserves continuity of orbit maps. -/
theorem central_orbit_continuous (b : Bool) (hs : ∀ x, Continuous fun g ↦ π g x) :
    ∀ x : centralPart π b, Continuous fun g ↦ centralAction d π b g x := by
  intro x
  apply continuous_induced_rng.2
  change Continuous fun g => π g (x : E)
  exact hs (x : E)

end BMSZ.Theory.LeviExtension
