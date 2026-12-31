import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesRankRepresentative

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket RealProducts
variable {Γ : Type} {n : ℕ} {ψ : Character D.U}

/-- Lift an arbitrary finite sequence of classes to actual simple pairs. -/
theorem bound_choose (m : ℕ) (e : Fin m → Classes I Z χ) : ∃ f : Fin m → HCModule S, ∃ hm : ∀ i, Member I Z χ (f i), ∀ i, toClass I Z χ (f i) (hm i) = e i := by
  classical
  exact ⟨fun i => (count_representative (e i)).choose,
    fun i => (count_representative (e i)).choose_spec.choose,
    fun i => (count_representative (e i)).choose_spec.choose_spec⟩

end BMSZ.Counting.Continuation.AV.Packet
