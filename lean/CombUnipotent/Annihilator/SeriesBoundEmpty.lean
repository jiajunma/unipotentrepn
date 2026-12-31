import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket RealProducts
variable {Γ : Type} {n : ℕ} {ψ : Character D.U}

/-- Zero is a bound precisely for the empty packet. -/
theorem bound_empty : ListBound I Z χ 0 ↔ ∀ X : HCModule S, ¬ Member I Z χ X := by
  constructor
  · intro h X hX
    have hle := h 1 (fun _ => X) (fun _ => hX) (fun i j _ => Subsingleton.elim i j)
    simp at hle
  · intro h m Y hmem hneq
    by_contra hm
    have hpos : 0 < m := Nat.not_le.mp hm
    exact h (Y ⟨0, hpos⟩) (hmem ⟨0, hpos⟩)

end BMSZ.Counting.Continuation.AV.Packet
