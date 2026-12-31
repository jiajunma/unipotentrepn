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

/-- A power contained in a proper ideal has positive exponent. -/
theorem positive_power {m : ℕ} (hi : I ≠ ⊤) (h : MixedBound.Power J m I) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exfalso
    apply hi
    apply top_unique
    intro x hx
    have h1 : (1 : R) ∈ I := by
      have h' := h [] (by simp) (by simp)
      simpa using h'
    simpa using I.mul_mem_left x 1 h1
  · exact hm

end BMSZ.AC.RankBound
