import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesBoundLength

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket RealProducts
variable {Γ : Type} {n : ℕ} {ψ : Character D.U}

/-- A uniform list bound implies finiteness of the quotient. -/
theorem bound_finite (h : ListBound I Z χ n) : Finite (Classes I Z χ) := by
  by_contra hfin
  letI : Infinite (Classes I Z χ) := ⟨hfin⟩
  let j : ℕ ↪ Classes I Z χ := Infinite.natEmbedding (Classes I Z χ)
  have hinj : Function.Injective (fun k : Fin (n + 1) => j k.val) := by
    intro a b hab
    apply Fin.ext
    exact j.injective hab
  have hle := bound_length h (n + 1) (fun k : Fin (n + 1) => j k.val) hinj
  omega

end BMSZ.Counting.Continuation.AV.Packet
