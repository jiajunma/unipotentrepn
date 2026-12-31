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

/-- Every proper ideal over the invariant equations lies in one of the two lifts. -/
theorem contained_in_lift (u : Duflo R) (hi : I ≠ ⊤) (he : F.Equations χ I) :
    I ≤ maximal u χ ∨ I ≤ maximal u (F.other χ) := by
  obtain ⟨M, hIM, hM⟩ := Central.extend hi
  have hM' := (F.all_maximal u χ M).mp ⟨hM, F.equations_mono hIM he⟩
  rcases hM' with rfl | rfl
  · exact Or.inl hIM
  · exact Or.inr hIM

end BMSZ.AC.RankBound
