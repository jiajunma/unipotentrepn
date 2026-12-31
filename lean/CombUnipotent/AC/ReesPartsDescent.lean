import CombUnipotent.AC.ReesPartsAction
import CombUnipotent.AC.ReesPartsKernel
import CombUnipotent.AC.ReesPartsFactor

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

/-- The positive part descends uniquely to the real matrix group. -/
theorem central_positive_descends : ∃! r : A.native.defining.space.realGroup →* (centralPart π false →L[ℂ] centralPart π false), ∀ g, r (A.native.defining.data.rep g) = centralAction d π false g := by
  refine factor_through_matrix A.native.defining.data.rep (ClassicalGroup.onto A) (centralAction d π false) ?_
  intro g hg
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact central_positive_kernel d π g hg x.val x.property

end BMSZ.Theory.LeviExtension
