import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- A positive coordinate under the fibre bound determines the index. -/
theorem count_point (π : Ω → L) (i : L) (x : Ω) (k : ℕ) (hp : 0 < k) (hb : k ≤ (if π x = i then 1 else 0)) : π x = i := by
  by_contra h
  have hk : k ≤ 0 := by simpa [h] using hb
  omega

end BMSZ.Counting.Continuation.AV.Packet
