import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- The number of shifted paintings is the fixed-list length. -/
theorem mixed_shift_count :
    Nat.card (Shifted ν bs.sum pq) = (fixedList ν.colLens bs.sum pq).length := by
  classical
  have hn : (fixedList ν.colLens bs.sum pq).Nodup := (signedList_nodup _).filter _
  rw [Nat.card_congr ((shiftedSigns ν bs.sum pq).trans (listEquiv ν bs.sum pq).symm)]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hn]

end BMSZ.TypeA.Induction
