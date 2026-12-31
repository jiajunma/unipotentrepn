import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairRestriction
import CombUnipotent.Annihilator.SeriesPairQuotient

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- A short exact sequence preserves the two block requirements on both sides. -/
theorem series_blocks (h : Short U X Y) (hb : InBlock I Z χ X) :
    InBlock I Z χ U ∧ InBlock I Z χ Y := by
  rcases h with ⟨j, p, hj, hp, hi, hs, hk⟩
  exact ⟨series_restriction (I := I) (Z := Z) (χ := χ) j hj hi hb,
    series_quotient (I := I) (Z := Z) (χ := χ) p hp hs hb⟩

end BMSZ.Counting.Continuation.AV.Packet
