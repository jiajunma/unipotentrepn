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

/-- Quotient growth is exactly the dimension bound on the actual Lie dual. -/
theorem growth_iff_dim (P : AV.PBW E R) : MixedBound.Growth I b ↔ AV.DualSpace.dim (P.variety I) ≤ b := by
  rw [P.dim_variety I, P.dimension_le (I := I) (n := b)]

end BMSZ.AC.RankBound
