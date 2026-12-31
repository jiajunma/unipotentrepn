import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesBoundChoose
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

/-- The list bound applies to any finite sequence of distinct classes. -/
theorem bound_length (h : ListBound I Z χ n) (m : ℕ)
    (e : Fin m → Classes I Z χ) (he : Function.Injective e) : m ≤ n := by
  obtain ⟨f, hm, heq⟩ := bound_choose m e
  refine h m f hm ?_
  intro i j hij
  apply he
  rw [← heq i, ← heq j]
  exact count_class_sound (hm i) (hm j) hij

end BMSZ.Counting.Continuation.AV.Packet
