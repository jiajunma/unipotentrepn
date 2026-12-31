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

/-- The sector inclusion is an actual injection of label types. -/
theorem bound_embed (T : RealLabels S Γ) (c : Central R) (lam : B.Weight) (q : Q.Q) (hz : Over (c.χ (lam + q.val)) I) : Nonempty ({i : Γ // InBlock I Z χ (T.obj i)} ↪ ↥(over c lam q T I)) := by
  refine ⟨⟨fun i => ⟨i.val, bound_over T c lam q hz i⟩, ?_⟩⟩
  intro a b h
  apply Subtype.ext
  exact congrArg (fun u : ↥(over c lam q T I) => u.val) h

end BMSZ.Counting.Continuation.AV.Packet
