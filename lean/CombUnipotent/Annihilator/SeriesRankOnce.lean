import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankExhaust
import CombUnipotent.Annihilator.SeriesRankUnique

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Every simple pair belongs to a unique index of the saturated list. -/
theorem count_once [Finite L] (f : L → HCModule S)
    (hm : ∀ i, Member I Z χ (f i))
    (hf : ∀ i j, (f i).Equivalent (f j) → i = j)
    (h : ListBound I Z χ (Nat.card L))
    (X : HCModule S) (hx : Member I Z χ X) :
    ∃! i, (f i).Equivalent X := by
  obtain ⟨i, hi⟩ := count_exhaust f hm hf h X hx
  refine ⟨i, hi, ?_⟩
  intro j hj
  exact count_unique f hf hj hi

end BMSZ.Counting.Continuation.AV.Packet
