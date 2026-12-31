import CombUnipotent.Annihilator.ActualProjection
import CombUnipotent.Annihilator.Series
import CombUnipotent.AC.DualUnions
import CombUnipotent.Theory.MixedBoundGrowthCriterion
import CombUnipotent.Theory.DufloMatrix
import CombUnipotent.AC.OrbitBoundExtend
import CombUnipotent.AC.OrbitBoundMonotone
import CombUnipotent.AC.OrbitBoundEqual

noncomputable section
namespace BMSZ.AC.RankBound
open Module Counting.Continuation Theory Theory.TypeAPacket
open scoped Classical

variable {R E Z : Type} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {I J : TwoSidedIdeal R} {χ : Character R}
  {F : Central.Extension R Z} {b : ℕ}

/-- Any proper ideal over the invariant equations has dimension at least that of the first lift. -/
theorem lift_lower (P : AV.PBW E R) (u : Duflo R) (hi : I ≠ ⊤) (he : F.Equations χ I) : AV.DualSpace.dim (P.variety (maximal u χ)) ≤ AV.DualSpace.dim (P.variety I) := by
  rcases contained_in_lift u hi he with h | h
  · exact dim_antitone P h
  · calc
      AV.DualSpace.dim (P.variety (maximal u χ)) =
          AV.DualSpace.dim (P.variety (maximal u (F.other χ))) :=
        dim_companion P u F χ
      _ ≤ AV.DualSpace.dim (P.variety I) := dim_antitone P h

end BMSZ.AC.RankBound
