import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The identity is an equivalence of algebraic pairs. -/
theorem series_refl (X : HCModule S) : HCModule.Equivalent X X := by
  refine ⟨LinearEquiv.refl ℂ X.M.V, ?_, ?_⟩
  · intro r v
    rfl
  · intro k v
    rfl

end BMSZ.Counting.Continuation.AV.Packet
