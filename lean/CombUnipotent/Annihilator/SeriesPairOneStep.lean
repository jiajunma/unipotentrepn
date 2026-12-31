import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairProjected

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- A short exact sequence with zero kernel is an equivalence of the actual pairs. -/
theorem series_one_step (h : Short U X Y) (hz : Subsingleton U.M.V) :
    HCModule.Equivalent X Y := by
  obtain ⟨j, p, hj, hp, hi, hs, hk⟩ := h
  have hb : Function.Bijective p :=
    series_projected (U := U) (X := X) (Y := Y) j p hs hk hz
  refine ⟨LinearEquiv.ofBijective p hb, ?_, ?_⟩
  · intro r v
    exact hp.1 r v
  · intro k v
    exact hp.2 k v

end BMSZ.Counting.Continuation.AV.Packet
