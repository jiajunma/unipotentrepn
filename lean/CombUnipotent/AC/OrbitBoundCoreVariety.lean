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

/-- The full stable variety is the union of the two ordinary varieties. -/
theorem variety_core (P : AV.PBW E R) (u : Duflo R) (F : Central.Extension R Z) (χ : Character R) :
    P.variety (F.core u χ) = P.variety (maximal u χ) ∪ P.variety (maximal u (F.other χ)) := by
  exact variety_inf P (maximal u χ) (maximal u (F.other χ))

end BMSZ.AC.RankBound
