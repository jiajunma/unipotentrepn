import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- An injective arrow into a pair killed by the ideal has the same ideal bound. -/
theorem series_kernel (f : X.M.V →ₗ[ℂ] Y.M.V) (hf : Respects X Y f) (hi : Function.Injective f) (h : I ≤ Y.M.ann) : I ≤ X.M.ann := by
  intro r hr
  apply BMSZ.Theory.Annihilator.mem.mpr
  intro v
  apply hi
  rw [hf.1 r v, map_zero]
  exact BMSZ.Theory.Annihilator.mem.mp (h hr) (f v)

end BMSZ.Counting.Continuation.AV.Packet
