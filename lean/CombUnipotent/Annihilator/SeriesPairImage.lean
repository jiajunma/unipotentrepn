import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- A quotient of a pair killed by the ideal is killed by it. -/
theorem series_image (f : X.M.V →ₗ[ℂ] Y.M.V) (hf : Respects X Y f) (hs : Function.Surjective f) (h : I ≤ X.M.ann) : I ≤ Y.M.ann := by
  intro r hr
  apply BMSZ.Theory.Annihilator.mem.mpr
  intro v
  obtain ⟨w, hw⟩ := hs v
  rw [← hw, ← hf.1]
  rw [BMSZ.Theory.Annihilator.mem.mp (h hr) w, map_zero]

end BMSZ.Counting.Continuation.AV.Packet
