import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesBoundBlock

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

/-- Use the finite real block hypothesis only for finiteness over the given ideal. -/
theorem bound_coherent (T : RealLabels S Γ) (c : Central R) (lam : B.Weight) (q : Q.Q) (hz : Over (c.χ (lam + q.val)) I) (hf : FiniteReal T) (hb : Nat.card (over c lam q T I) ≤ n) :
    ListBound I Z χ n := by exact bound_block T c lam q hz (finite_over c lam q (X := T) hf I) hb

end BMSZ.Counting.Continuation.AV.Packet
