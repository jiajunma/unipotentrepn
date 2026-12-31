import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesBoundLabels

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket RealProducts
variable {Γ : Type} {n : ℕ} {ψ : Character D.U}

/-- The cardinality of the packet agrees with the corresponding label count. -/
theorem bound_size (T : RealLabels S Γ) :
    Nat.card {i : Γ // InBlock I Z χ (T.obj i)} = Nat.card (Classes I Z χ) := by
  obtain ⟨e, _⟩ := bound_labels (I := I) (Z := Z) (χ := χ) T
  exact Nat.card_congr e

end BMSZ.Counting.Continuation.AV.Packet
