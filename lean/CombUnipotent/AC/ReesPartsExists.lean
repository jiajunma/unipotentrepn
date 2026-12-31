import CombUnipotent.Analysis.NativeRallisDeckComplement
import CombUnipotent.Theory.GeneralLinearDeckStage

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.Orbit BMSZ.Analysis BMSZ.Analysis.SectionTen
open StarExact QuotientDual InductionStep ClassicalGroup.RallisRange
open Moment Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData)

include d

/-- The nonidentity deck transformation exists and is unique in type M, including rank zero. -/
theorem unique_central_sign (hm : A.sig.kind = .M) : ∃! z : A.G, Deck.Sign z := by
  obtain ⟨z, hz, hu⟩ := BMSZ.Theory.MetaplecticLevi.unique_deck (d := d) (hm := hm)
  refine ⟨z, ?_, ?_⟩
  · simp only [Deck.Sign]
    aesop
  · intro y hy
    apply hu y
    simp only [Deck.Sign] at hy
    aesop

end BMSZ.Theory.LeviExtension
