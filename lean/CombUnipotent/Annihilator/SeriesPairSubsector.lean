import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The prescribed kernel character restricts across an injection. -/
theorem series_subsector (f : X.M.V →ₗ[ℂ] Y.M.V) (hf : Respects X Y f) (hi : Function.Injective f) (h : ∀ z : Z, ∀ v, Y.action z.val v = χ z • v) : ∀ z : Z, ∀ v, X.action z.val v = χ z • v := by
  intro z v
  apply hi
  rw [hf.2 z v, h z (f v)]
  simp

end BMSZ.Counting.Continuation.AV.Packet
