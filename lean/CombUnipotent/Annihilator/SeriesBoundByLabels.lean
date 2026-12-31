import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesBoundCriterion
import CombUnipotent.Annihilator.SeriesBoundSize
import CombUnipotent.Annihilator.SeriesBoundFiniteLabels

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket RealProducts
variable {Γ : Type} {n : ℕ} {ψ : Character D.U}

/-- A sharp list test on any faithful enumeration of simple pairs. -/
theorem bound_by_labels (T : RealLabels S Γ) (n : ℕ) :
    ListBound I Z χ n ↔ Finite {i : Γ // InBlock I Z χ (T.obj i)} ∧ Nat.card {i : Γ // InBlock I Z χ (T.obj i)} ≤ n := by
  rw [bound_criterion I Z χ n,
    ← bound_finite_labels (I := I) (Z := Z) (χ := χ) T,
    ← bound_size (I := I) (Z := Z) (χ := χ) T]

end BMSZ.Counting.Continuation.AV.Packet
