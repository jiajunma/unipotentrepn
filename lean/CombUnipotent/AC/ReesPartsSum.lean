import CombUnipotent.AC.ReesPartsAction
import CombUnipotent.AC.ReesPartsSplit
import CombUnipotent.Analysis.StarCompactFamily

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

/-- Addition identifies the product action with the original one. -/
theorem central_sum_intertwines : ∃ e : (∀ b : Bool, ↥(centralPart π b)) ≃L[ℂ] E, (∀ x, e x = (x false).val + (x true).val) ∧ (∀ g x, e (StarExact.IntegralTests.piAct (fun b => ⇑(centralAction d π b)) g x) = π g (e x)) := by
  obtain ⟨e, he⟩ := central_sum_equiv d π
  refine ⟨e, he, ?_⟩
  intro g x
  calc
    e (StarExact.IntegralTests.piAct (fun b => ⇑(centralAction d π b)) g x) =
        ((StarExact.IntegralTests.piAct (fun b => ⇑(centralAction d π b)) g x) false).val +
          ((StarExact.IntegralTests.piAct (fun b => ⇑(centralAction d π b)) g x) true).val := he _
    _ = (π g) (x false).val + (π g) (x true).val := by rfl
    _ = (π g) ((x false).val + (x true).val) := (map_add (π g) _ _).symm
    _ = π g (e x) := by rw [he x]

end BMSZ.Theory.LeviExtension
