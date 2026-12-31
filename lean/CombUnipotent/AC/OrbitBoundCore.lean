import CombUnipotent.Annihilator.ActualProjection
import CombUnipotent.Annihilator.Series
import CombUnipotent.AC.DualUnions
import CombUnipotent.Theory.MixedBoundGrowthCriterion
import CombUnipotent.Theory.DufloMatrix
import CombUnipotent.AC.OrbitBoundMaximum
import CombUnipotent.AC.OrbitBoundEqual

noncomputable section
namespace BMSZ.AC.RankBound
open Module Counting.Continuation Theory Theory.TypeAPacket
open scoped Classical

variable {R E Z : Type} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {I J : TwoSidedIdeal R} {χ : Character R}
  {F : Central.Extension R Z} {b : ℕ}

/-- The full stable core has the dimension of either ordinary maximal ideal. -/
theorem dim_core (P : AV.PBW E R) (u : Duflo R) (F : Central.Extension R Z) (χ : Character R) : AV.DualSpace.dim (P.variety (F.core u χ)) = AV.DualSpace.dim (P.variety (maximal u χ)) := by
  change AV.DualSpace.dim (P.variety (maximal u χ ⊓ maximal u (F.other χ))) =
    AV.DualSpace.dim (P.variety (maximal u χ))
  rw [dim_inf, ← dim_companion P u F χ, max_self]

end BMSZ.AC.RankBound
