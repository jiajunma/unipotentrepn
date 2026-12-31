import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Unitary.MixedFibreFinite
import CombUnipotent.Unitary.MixedFibreShiftCount
import CombUnipotent.Unitary.MixedFibreOrbits

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.TypeA.Induction.Representative
variable {μ ν : YoungDiagram} {bs : DualPart} {pq : Signs}

/-- Use the corrected fixed-list bound at the exact parameter cardinality. -/
theorem unitary_upper (h : ListBound I Z χ (fixedList ν.colLens bs.sum pq).length) :
    ListBound I Z χ (Nat.card (Shifted ν bs.sum pq)) := by
  rw [mixed_shift_count (ν := ν) (bs := bs) (pq := pq)]
  exact h

end BMSZ.Counting.Continuation.AV.Packet
