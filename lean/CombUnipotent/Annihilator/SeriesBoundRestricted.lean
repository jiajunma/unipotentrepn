import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesBoundEmbed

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

/-- Finiteness and the upper bound descend to the prescribed sector. -/
theorem bound_restricted (T : RealLabels S Γ) (c : Central R) (lam : B.Weight) (q : Q.Q)
    (hz : Over (c.χ (lam + q.val)) I) (hf : Finite (over c lam q T I)) :
    Finite {i : Γ // InBlock I Z χ (T.obj i)} ∧
      Nat.card {i : Γ // InBlock I Z χ (T.obj i)} ≤
        Nat.card (over c lam q T I) := by
  classical
  obtain ⟨e⟩ := bound_embed (Z := Z) (χ := χ) T c lam q hz
  letI : Finite (over c lam q T I) := hf
  exact ⟨Finite.of_injective e e.injective,
    Nat.card_le_card_of_injective e e.injective⟩

end BMSZ.Counting.Continuation.AV.Packet
