import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairKernel
import CombUnipotent.Annihilator.SeriesPairSubsector

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The entire block condition restricts across an injection. -/
theorem series_restriction (f : X.M.V →ₗ[ℂ] Y.M.V) (hf : Respects X Y f) (hi : Function.Injective f) (hb : InBlock I Z χ Y) : InBlock I Z χ X := by exact ⟨series_kernel (X := X) (Y := Y) (I := I) (f := f) (hf := hf) (hi := hi) (h := hb.1), series_subsector (X := X) (Y := Y) (Z := Z) (χ := χ) (f := f) (hf := hf) (hi := hi) (h := hb.2)⟩

end BMSZ.Counting.Continuation.AV.Packet
