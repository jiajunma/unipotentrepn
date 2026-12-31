import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesRankInjective

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket RealProducts
variable {Γ : Type} {n : ℕ} {ψ : Character D.U}

/-- A cardinal bound for a finite quotient controls finite lists. -/
theorem bound_lists (hf : Finite (Classes I Z χ))
    (hc : Nat.card (Classes I Z χ) ≤ n) : ListBound I Z χ n := by
  letI : Finite (Classes I Z χ) := hf
  intro m f hm hs
  have hcard := Nat.card_le_card_of_injective
    (fun i => toClass I Z χ (f i) (hm i))
    (count_injective f hm hs)
  simpa [Nat.card_fin] using hcard.trans hc

end BMSZ.Counting.Continuation.AV.Packet
