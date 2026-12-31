import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesBoundByLabels

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket RealProducts
variable {Γ : Type} {n : ℕ} {ψ : Character D.U}

/-- The relation-set construction supplies the labels without a finiteness input. -/
theorem bound_canonical (I : TwoSidedIdeal D.U) (Z : Subgroup S.K.G) (χ : Z → ℂ) (n : ℕ) :
    ListBound I Z χ n ↔ Finite {i : S.SimpleIndex // InBlock I Z χ (S.simpleLabels.obj i)} ∧ Nat.card {i : S.SimpleIndex // InBlock I Z χ (S.simpleLabels.obj i)} ≤ n := by
  exact bound_by_labels (I := I) (Z := Z) (χ := χ) S.simpleLabels n

end BMSZ.Counting.Continuation.AV.Packet
