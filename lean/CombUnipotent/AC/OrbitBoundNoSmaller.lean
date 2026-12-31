import CombUnipotent.Annihilator.ActualProjection
import CombUnipotent.Annihilator.Series
import CombUnipotent.AC.DualUnions
import CombUnipotent.Theory.MixedBoundGrowthCriterion
import CombUnipotent.Theory.DufloMatrix
import CombUnipotent.AC.OrbitBoundCore
import CombUnipotent.AC.OrbitBoundGrowth

noncomputable section
namespace BMSZ.AC.RankBound
open Module Counting.Continuation Theory Theory.TypeAPacket
open scoped Classical

variable {R E Z : Type} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {I J : TwoSidedIdeal R} {χ : Character R}
  {F : Central.Extension R Z} {b : ℕ}

/-- No smaller growth exponent occurs for the maximal quotient at the given lower bound. -/
theorem exclude_smaller (P : AV.PBW E R) (u : Duflo R) (F : Central.Extension R Z) (χ : Character R) (hl : b ≤ AV.DualSpace.dim (P.variety (F.core u χ))) : ∀ d < b, ¬ MixedBound.Growth (maximal u χ) d := by
  rw [dim_core P u F χ] at hl
  intro d hd h
  have hdim : AV.DualSpace.dim (P.variety (maximal u χ)) ≤ d :=
    (growth_iff_dim (I := maximal u χ) (b := d) P).mp h
  exact (not_le_of_gt hd) (hl.trans hdim)

end BMSZ.AC.RankBound
