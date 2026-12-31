import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairSymm
import CombUnipotent.Annihilator.SeriesPairTrans

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- An isomorphism class can occur at most once. -/
theorem count_unique (f : L → HCModule S) (hf : ∀ i j, HCModule.Equivalent (f i) (f j) → i = j) {i j : L} (hi : HCModule.Equivalent (f i) X) (hj : HCModule.Equivalent (f j) X) : i = j := by
  exact hf i j (series_trans hi (series_symm hj))

end BMSZ.Counting.Continuation.AV.Packet
