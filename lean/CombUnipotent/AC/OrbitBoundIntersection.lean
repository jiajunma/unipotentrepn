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

/-- The variety of the intersection of two ideals is the union of their varieties. -/
theorem variety_inf (P : AV.PBW E R) (I J : TwoSidedIdeal R) :
    P.variety (I ⊓ J) = P.variety I ∪ P.variety J := by
  apply le_antisymm
  · refine P.variety_mul ?_
    intro x hx y hy
    exact ⟨I.mul_mem_right _ _ hx, J.mul_mem_left _ _ hy⟩
  · exact Set.union_subset (P.antitone inf_le_left) (P.antitone inf_le_right)

end BMSZ.AC.RankBound
