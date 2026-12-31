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

/-- The two lifts of an invariant character have the same growth bounds. -/
theorem companion_growth (u : Duflo R) (F : Central.Extension R Z) (χ : Character R) :
    MixedBound.Growth (maximal u χ) b ↔
      MixedBound.Growth (maximal u (F.other χ)) b := by
  constructor
  · intro h
    apply MixedBound.companion u F (F.other χ)
    rw [F.twice χ]
    exact h
  · exact MixedBound.companion u F χ

end BMSZ.AC.RankBound
