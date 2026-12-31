import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesBoundCharacter

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket RealProducts
variable {Γ : Type} {n : ℕ} {ψ : Character D.U}
variable {B : Flag D} {R : B.Roots} {Q : R.Lattice}

/-- The actual sector lies among the coherent-family labels over the ideal. -/
theorem bound_over (T : RealLabels S Γ) (c : Central R) (lam : B.Weight) (q : Q.Q)
    (hz : Over (c.χ (lam + q.val)) I)
    (i : {i : Γ // InBlock I Z χ (T.obj i)}) :
    i.val ∈ over c lam q T I := by
  exact ⟨bound_character hz i.property.1, i.property.1⟩

end BMSZ.Counting.Continuation.AV.Packet
