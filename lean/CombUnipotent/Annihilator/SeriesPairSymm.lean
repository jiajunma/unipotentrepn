import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The inverse respects both actions. -/
theorem series_symm (e : HCModule.Equivalent X Y) : HCModule.Equivalent Y X := by
  obtain ⟨f, hf, hk⟩ := e
  refine ⟨f.symm, ?_, ?_⟩
  · intro r v
    apply f.injective
    rw [f.apply_symm_apply, hf, f.apply_symm_apply]
  · intro k v
    apply f.injective
    rw [f.apply_symm_apply, hk, f.apply_symm_apply]

end BMSZ.Counting.Continuation.AV.Packet
