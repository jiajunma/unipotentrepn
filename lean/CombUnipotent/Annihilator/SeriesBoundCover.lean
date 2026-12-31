import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesRankRepresentative
import CombUnipotent.Annihilator.SeriesPairMember
import CombUnipotent.Annihilator.SeriesPairSymm
import CombUnipotent.Annihilator.SeriesRankClassSound

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket RealProducts
variable {Γ : Type} {n : ℕ} {ψ : Character D.U}

/-- Every packet class has a representative among the sector labels. -/
theorem bound_cover (T : RealLabels S Γ) : Function.Surjective (fun i : {i : Γ // InBlock I Z χ (T.obj i)} => toClass I Z χ (T.obj i.val) ⟨T.simple i.val, i.property⟩) := by
  intro c
  obtain ⟨X, hx, hc⟩ := count_representative c
  obtain ⟨i, e⟩ := T.exhaustive X hx.1
  have hm : Member I Z χ (T.obj i) := series_member (series_symm e) hx
  refine ⟨⟨i, hm.2⟩, ?_⟩
  exact (count_class_sound hm hx (series_symm e)).trans hc

end BMSZ.Counting.Continuation.AV.Packet
