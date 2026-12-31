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

/-- All lifts of the identity fix every vector of the positive part. -/
theorem central_positive_kernel (g : A.G) (hg : A.native.defining.data.rep g = 1) (x : E) (hx : x ∈ centralPart π false) : π g x = x := by
  by_cases hg1 : g = 1
  · simp [hg1]
  · have hM : A.sig.kind = .M := by
      by_contra h
      exact hg1 (d.standard.faithful h (hg.trans (map_one _).symm))
    exact (Deck.projection_zero_iff d π (z := g) ⟨hM, hg, hg1⟩ x).mp hx

end BMSZ.Theory.LeviExtension
