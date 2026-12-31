import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesBoundFinite
import CombUnipotent.Annihilator.SeriesBoundCard
import CombUnipotent.Annihilator.SeriesBoundLists

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket RealProducts
variable {Γ : Type} {n : ℕ} {ψ : Character D.U}

/-- The cardinal criterion includes finiteness of the class space. -/
theorem bound_criterion (I : TwoSidedIdeal D.U) (Z : Subgroup S.K.G) (χ : Z → ℂ) (n : ℕ) :
    ListBound I Z χ n ↔ Finite (Classes I Z χ) ∧ Nat.card (Classes I Z χ) ≤ n := by
  constructor
  · intro h
    exact ⟨bound_finite (I := I) (Z := Z) (χ := χ) h,
      bound_card (I := I) (Z := Z) (χ := χ) h⟩
  · rintro ⟨hf, hc⟩
    exact bound_lists (I := I) (Z := Z) (χ := χ) hf hc

end BMSZ.Counting.Continuation.AV.Packet
