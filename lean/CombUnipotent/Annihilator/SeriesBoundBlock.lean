import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesBoundByLabels
import CombUnipotent.Annihilator.SeriesBoundRestricted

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

/-- A bound on the full coherent block yields the sector list bound. -/
theorem bound_block (T : RealLabels S Γ) (c : Central R) (lam : B.Weight) (q : Q.Q) (hz : Over (c.χ (lam + q.val)) I) (hf : Finite (over c lam q T I)) (hb : Nat.card (over c lam q T I) ≤ n) :
    ListBound I Z χ n := by
  apply (bound_by_labels T n).mpr
  obtain ⟨hfin, hle⟩ := bound_restricted (Z := Z) (χ := χ) T c lam q hz hf
  exact ⟨hfin, le_trans hle hb⟩

end BMSZ.Counting.Continuation.AV.Packet
