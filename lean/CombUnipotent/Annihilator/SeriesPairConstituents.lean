import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairBlocks

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Every constituent of a series on a block object is a simple block object. -/
theorem series_constituents (t : Series X l) (hb : InBlock I Z χ X) :
    ∀ Y ∈ l, Member I Z χ Y := by
  revert hb
  induction t with
  | nil =>
      intro hb Y hY
      simp at hY
  | @cons U' X' Y' l' e s t ih =>
      intro hb Y hY
      have hblocks := series_blocks (I := I) (Z := Z) (χ := χ) e hb
      rcases List.mem_cons.mp hY with h | h
      · subst Y
        exact ⟨s, hblocks.2⟩
      · exact ih hblocks.1 Y h

end BMSZ.Counting.Continuation.AV.Packet
