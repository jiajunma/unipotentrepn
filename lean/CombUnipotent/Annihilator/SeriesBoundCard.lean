import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesBoundLength
import CombUnipotent.Annihilator.SeriesBoundFinite

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket RealProducts
variable {Γ : Type} {n : ℕ} {ψ : Character D.U}

/-- A uniform list bound controls the true finite cardinality. -/
theorem bound_card (h : ListBound I Z χ n) : Nat.card (Classes I Z χ) ≤ n := by
  letI : Finite (Classes I Z χ) := bound_finite h
  exact bound_length h _ (Finite.equivFin (Classes I Z χ)).symm
    (Finite.equivFin (Classes I Z χ)).symm.injective

end BMSZ.Counting.Continuation.AV.Packet
