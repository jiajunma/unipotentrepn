import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairSimple
import CombUnipotent.Annihilator.SeriesPairBlockEquiv

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The simple block predicate pulls back through an equivalence. -/
theorem series_member (e : HCModule.Equivalent X Y) (hy : Member I Z χ Y) : Member I Z χ X := by
  exact ⟨series_simple e hy.1, series_block_equiv (I := I) (Z := Z) (χ := χ) e hy.2⟩

end BMSZ.Counting.Continuation.AV.Packet
