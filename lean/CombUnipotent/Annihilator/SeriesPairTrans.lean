import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Equivalence of pairs is transitive. -/
theorem series_trans (e : HCModule.Equivalent X Y) (g : HCModule.Equivalent Y U) : HCModule.Equivalent X U := by
  rcases e with ⟨p, hp, hp'⟩
  rcases g with ⟨q, hq, hq'⟩
  refine ⟨p.trans q, ?_, ?_⟩
  · intro r v
    simp only [LinearEquiv.trans_apply]
    rw [hp r v, hq r (p v)]
  · intro k v
    simp only [LinearEquiv.trans_apply]
    rw [hp' k v, hq' k (p v)]

end BMSZ.Counting.Continuation.AV.Packet
