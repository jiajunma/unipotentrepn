import CombUnipotent.Annihilator.ActualProjection
import CombUnipotent.Annihilator.Series
import CombUnipotent.AC.DualUnions
import CombUnipotent.Theory.MixedBoundGrowthCriterion
import CombUnipotent.Theory.DufloMatrix
import CombUnipotent.AC.OrbitBoundGrowth
import CombUnipotent.AC.OrbitBoundNoSmaller
import CombUnipotent.AC.OrbitBoundPowerPos

noncomputable section
namespace BMSZ.AC.RankBound
open Module Counting.Continuation Theory Theory.TypeAPacket
open scoped Classical

variable {R E Z : Type} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {I J : TwoSidedIdeal R} {χ : Character R}
  {F : Central.Extension R Z} {b : ℕ}

/-- The upper bound at the central character forces a positive power of the full stable ideal. -/
theorem positive_core_power
    (P : AV.PBW E R) (u : Duflo R) (hi : I ≠ ⊤) (he : F.Equations χ I)
    (hl : b ≤ AV.DualSpace.dim (P.variety (F.core u χ))) (hu : AV.DualSpace.dim (P.variety I) ≤ b) :
    ∃ m > 0, MixedBound.Power (F.core u χ) m I := by
  haveI : IsNoetherianRing R := MixedBound.noetherian P.filt
  have hg : MixedBound.Growth I b := (growth_iff_dim P).2 hu
  obtain ⟨m, hm⟩ := MixedBound.criterion u he hg (exclude_smaller P u F χ hl)
  exact ⟨m, positive_power hi hm, hm⟩

end BMSZ.AC.RankBound
