import CombUnipotent.Annihilator.ActualProjection
import CombUnipotent.Annihilator.Series
import CombUnipotent.AC.DualUnions
import CombUnipotent.Theory.MixedBoundGrowthCriterion
import CombUnipotent.Theory.DufloMatrix
import CombUnipotent.AC.OrbitBoundIntersection

noncomputable section
namespace BMSZ.AC.RankBound
open Module Counting.Continuation Theory Theory.TypeAPacket
open scoped Classical

variable {R E Z : Type} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {I J : TwoSidedIdeal R} {χ : Character R}
  {F : Central.Extension R Z} {b : ℕ}

/-- The dimension of the variety of an intersection is the larger dimension. -/
theorem dim_inf (P : AV.PBW E R) (I J : TwoSidedIdeal R) :
    AV.DualSpace.dim (P.variety (I ⊓ J)) =
      max (AV.DualSpace.dim (P.variety I)) (AV.DualSpace.dim (P.variety J)) := by
  rw [variety_inf]
  apply le_antisymm
  · exact ClassicalOrbit.union _ _ (le_max_left _ _) (le_max_right _ _)
  · exact max_le (AV.DualSpace.dim_mono Set.subset_union_left)
      (AV.DualSpace.dim_mono Set.subset_union_right)

end BMSZ.AC.RankBound
