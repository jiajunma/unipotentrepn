import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The prescribed kernel character descends across a surjection. -/
theorem series_quotsector (f : X.M.V →ₗ[ℂ] Y.M.V) (hf : Respects X Y f) (hs : Function.Surjective f) (h : ∀ z : Z, ∀ v, X.action z.val v = χ z • v) : ∀ z : Z, ∀ v, Y.action z.val v = χ z • v := by
  intro z v
  obtain ⟨w, hw⟩ := hs v
  rw [← hw, ← hf.2, h z w, map_smul]

end BMSZ.Counting.Continuation.AV.Packet
