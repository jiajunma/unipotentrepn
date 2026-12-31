import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Each quotient class admits a representative with the required membership. -/
theorem count_representative (c : Classes I Z χ) : ∃ X : HCModule S, ∃ hx : Member I Z χ X, toClass I Z χ X hx = c := by
  refine Quot.inductionOn c (fun q => ?_)
  exact ⟨q.val, q.property, rfl⟩

end BMSZ.Counting.Continuation.AV.Packet
