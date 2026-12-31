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

/-- An inclusion of ideals reverses the dimension of the associated varieties. -/
theorem dim_antitone (P : AV.PBW E R) (h : I ≤ J) : AV.DualSpace.dim (P.variety J) ≤ AV.DualSpace.dim (P.variety I) := by exact AV.DualSpace.dim_mono (P.antitone h)

end BMSZ.AC.RankBound
