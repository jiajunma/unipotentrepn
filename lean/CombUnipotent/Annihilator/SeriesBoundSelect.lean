import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesBoundOver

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

/-- Within the coherent-family block the sector cuts out precisely the desired labels. -/
theorem bound_select (T : RealLabels S Γ) (c : Central R) (lam : B.Weight) (q : Q.Q)
    (hz : Over (c.χ (lam + q.val)) I) (i : Γ) :
    InBlock I Z χ (T.obj i) ↔
      i ∈ over c lam q T I ∧
        ∀ z : Z, ∀ v, (T.obj i).action z.val v = χ z • v := by
  constructor
  · intro hb
    exact ⟨bound_over T c lam q hz ⟨i, hb⟩, hb.2⟩
  · intro h
    exact ⟨h.1.2, h.2⟩

end BMSZ.Counting.Continuation.AV.Packet
