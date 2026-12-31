import CombUnipotent.AC.ReesPartsTheorem
import CombUnipotent.AC.ReesPartsRankEquiv
import CombUnipotent.AC.ReesRankSum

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

/-- The two central contributions give a single rank reading on the original space. -/
theorem central_ranked {xs : DualPart} (w : Bool → SYD.Cycle)
    (h : ∀ b, ranked d xs (centralAction d π b) (w b)) :
    ranked d xs π (∑ b, w b) := by
  obtain ⟨e, _, he⟩ := (central_parts d π).1
  exact ranked_equiv d e he
    (ranked_direct_sum d (X := fun b => ↥(centralPart π b))
      (t := fun b => ⇑(centralAction d π b)) (w := w) h)

end BMSZ.Theory.LeviExtension
