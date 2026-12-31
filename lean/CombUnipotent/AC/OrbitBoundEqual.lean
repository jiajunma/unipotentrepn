import CombUnipotent.Annihilator.ActualProjection
import CombUnipotent.Annihilator.Series
import CombUnipotent.AC.DualUnions
import CombUnipotent.Theory.MixedBoundGrowthCriterion
import CombUnipotent.Theory.DufloMatrix
import CombUnipotent.AC.OrbitBoundGrowth
import CombUnipotent.AC.OrbitBoundCompanion

noncomputable section
namespace BMSZ.AC.RankBound
open Module Counting.Continuation Theory Theory.TypeAPacket
open scoped Classical

variable {R E Z : Type} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {I J : TwoSidedIdeal R} {χ : Character R}
  {F : Central.Extension R Z} {b : ℕ}

/-- The maximal ideals over the two extensions have equal dimension. -/
theorem dim_companion (P : AV.PBW E R) (u : Duflo R) (F : Central.Extension R Z) (χ : Character R) :
    AV.DualSpace.dim (P.variety (maximal u χ)) =
      AV.DualSpace.dim (P.variety (maximal u (F.other χ))) := by
  apply le_antisymm
  · rw [← growth_iff_dim P, companion_growth u F χ, growth_iff_dim P]
  · rw [← growth_iff_dim P, ← companion_growth u F χ, growth_iff_dim P]

end BMSZ.AC.RankBound
