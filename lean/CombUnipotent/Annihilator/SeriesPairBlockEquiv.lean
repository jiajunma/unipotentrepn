import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairRestriction

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Equivalence transports the ideal and compact action together. -/
theorem series_block_equiv (e : HCModule.Equivalent X Y) (hb : InBlock I Z χ Y) : InBlock I Z χ X := by
  rcases e with ⟨f, h1, h2⟩
  exact series_restriction (X := X) (Y := Y) (I := I) (Z := Z) (χ := χ) f.toLinearMap ⟨h1, h2⟩ f.injective hb

end BMSZ.Counting.Continuation.AV.Packet
