import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesRankClassExact

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket RealProducts
variable {Γ : Type} {n : ℕ} {ψ : Character D.U}

/-- The canonical class map on the sector labels is injective. -/
theorem bound_exact (T : RealLabels S Γ) :
    Function.Injective (fun i : {i : Γ // InBlock I Z χ (T.obj i)} =>
      toClass I Z χ (T.obj i.val) ⟨T.simple i.val, i.property⟩) := by
  intro i j h
  apply Subtype.ext
  apply T.distinct
  exact count_class_exact (I := I) (Z := Z) (χ := χ)
    ⟨T.simple i.val, i.property⟩ ⟨T.simple j.val, j.property⟩ h

end BMSZ.Counting.Continuation.AV.Packet
