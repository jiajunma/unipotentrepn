import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesBoundLabels

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket RealProducts
variable {Γ : Type} {n : ℕ} {ψ : Character D.U}

/-- The sector labels are finite exactly when the classes are finite. -/
theorem bound_finite_labels (T : RealLabels S Γ) :
    Finite {i : Γ // InBlock I Z χ (T.obj i)} ↔ Finite (Classes I Z χ) := by
  obtain ⟨e, -⟩ := bound_labels (I := I) (Z := Z) (χ := χ) T
  constructor
  · intro h
    letI := h
    exact Finite.of_injective e.symm e.symm.injective
  · intro h
    letI := h
    exact Finite.of_injective e e.injective

end BMSZ.Counting.Continuation.AV.Packet
