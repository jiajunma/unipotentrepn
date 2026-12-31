import CombUnipotent.Annihilator.ActualProjection
import CombUnipotent.Annihilator.Series
import CombUnipotent.AC.DualUnions
import CombUnipotent.Theory.MixedBoundGrowthCriterion
import CombUnipotent.Theory.DufloMatrix
import CombUnipotent.AC.OrbitBoundCoreEquation

noncomputable section
namespace BMSZ.AC.RankBound
open Module Counting.Continuation Theory Theory.TypeAPacket
open scoped Classical

variable {R E Z : Type} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {I J : TwoSidedIdeal R} {χ : Character R}
  {F : Central.Extension R Z} {b : ℕ}

/-- A proper stable ideal containing the core equals it. -/
theorem stable_eq_core (u : Duflo R) (hi : I ≠ ⊤) (hk : F.core u χ ≤ I) (hs : ∀ x ∈ I, F.swap x ∈ I) : I = F.core u χ := by
  exact le_antisymm (F.greatest u hi (equations_of_core u hk) hs) hk

end BMSZ.AC.RankBound
