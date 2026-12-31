import CombUnipotent.Annihilator.ActualProjection
import CombUnipotent.Annihilator.Series
import CombUnipotent.AC.DualUnions
import CombUnipotent.Theory.MixedBoundGrowthCriterion
import CombUnipotent.Theory.DufloMatrix
import CombUnipotent.AC.OrbitBoundCore
import CombUnipotent.AC.OrbitBoundEither

noncomputable section
namespace BMSZ.AC.RankBound
open Module Counting.Continuation Theory Theory.TypeAPacket
open scoped Classical

variable {R E Z : Type} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {I J : TwoSidedIdeal R} {χ : Character R}
  {F : Central.Extension R Z} {b : ℕ}

/-- The lower bound for the stable core holds for every proper ideal over the invariant equations. -/
theorem proper_lower
    (P : AV.PBW E R) (u : Duflo R) (hi : I ≠ ⊤) (he : F.Equations χ I)
    (hl : b ≤ AV.DualSpace.dim (P.variety (F.core u χ))) :
    b ≤ AV.DualSpace.dim (P.variety I) := by
  rw [dim_core P u F χ] at hl
  exact hl.trans (lift_lower P u hi he)

end BMSZ.AC.RankBound
