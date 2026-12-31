import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Nontriviality pulls back across a surjective linear map. -/
theorem series_nontrivial (f : X.M.V →ₗ[ℂ] Y.M.V) (hs : Function.Surjective f) (h : Nontrivial Y.M.V) : Nontrivial X.M.V := by
  obtain ⟨y, z, hyz⟩ := h.exists_pair_ne
  obtain ⟨x, hx⟩ := hs y
  obtain ⟨w, hw⟩ := hs z
  refine ⟨⟨x, w, ?_⟩⟩
  intro hxw
  apply hyz
  rw [← hx, ← hw, hxw]

end BMSZ.Counting.Continuation.AV.Packet
