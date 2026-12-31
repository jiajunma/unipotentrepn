import CombUnipotent.Annihilator.ActualProjection
import CombUnipotent.Annihilator.Series
import CombUnipotent.AC.DualUnions
import CombUnipotent.Theory.MixedBoundGrowthCriterion
import CombUnipotent.Theory.DufloMatrix

noncomputable section
namespace BMSZ.AC.RankBound
open Module Counting.Continuation Theory Theory.TypeAPacket
open scoped Classical

variable {R E Z : Type} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {I J : TwoSidedIdeal R} {χ : Character R}
  {F : Central.Extension R Z} {b : ℕ}

/-- A stable ideal satisfies both containments at once. -/
theorem contained_in_both (u : Duflo R) (hi : I ≠ ⊤) (he : F.Equations χ I)
    (hs : ∀ x ∈ I, F.swap x ∈ I) :
    I ≤ (maximal u χ) ∧ I ≤ (maximal u (F.other χ)) := by
  have h := F.greatest u hi he hs
  exact ⟨h.trans inf_le_left, h.trans inf_le_right⟩

end BMSZ.AC.RankBound
