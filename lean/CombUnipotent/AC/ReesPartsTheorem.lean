import CombUnipotent.AC.ReesPartsSum
import CombUnipotent.AC.ReesPartsSign
import CombUnipotent.AC.ReesPartsDescent
import CombUnipotent.AC.ReesPartsCompactIff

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

/-- The two central parts on the original cover, with the full compact action. -/
theorem central_parts :
    (∃ e : (∀ b : Bool, ↥(centralPart π b)) ≃L[ℂ] E,
      (∀ x, e x = (x false).val + (x true).val) ∧
      ∀ g x, e (StarExact.IntegralTests.piAct (fun b => ⇑(centralAction d π b)) g x) =
        π g (e x)) ∧
    (∃! r : A.native.defining.space.realGroup →*
          (centralPart π false →L[ℂ] centralPart π false),
      ∀ g, r (A.native.defining.data.rep g) = centralAction d π false g) ∧
    InductionStep.Genuine A.native.defining (centralAction d π true) ∧
    ∀ (b : Bool) (x : ↥(centralPart π b)),
      FiniteOrbit A.native.K.subtype (centralAction d π b) x ↔
        FiniteOrbit A.native.K.subtype π x.val := by
  obtain ⟨e, he_sum, he_equiv⟩ := central_sum_intertwines d π
  exact ⟨⟨e, he_sum, he_equiv⟩,
    central_positive_descends d π,
    central_negative_genuine d π,
    fun b x => central_part_finite_iff d π b x⟩

end BMSZ.Theory.LeviExtension
