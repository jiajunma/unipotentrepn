import CombUnipotent.Cartans.RealMatrixQCentral

/-! # Reversing the ordered central extensions preserves the intersection -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.QuaternionOrientation
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Lines Sum Standard
open Orbit.Orientation (top gram anti flag_unit)
variable {n : ℕ}
open Theory Theory.Central Analysis.SectionTen
open Construction
variable {D : LocalData} {S : InductionStep.Stage} (P : Parameters D S)

variable [LocalAssumptions D]

theorem exchange_left : (exchange P).left = P.right := rfl

theorem exchange_right : (exchange P).right = P.left := by
  change TypeAPacket.maximal P.duflo (P.F.other (P.F.other P.χ)) = _
  rw [P.F.twice]
  rfl

theorem exchange_core : (exchange P).ideal = P.ideal := by
  change (exchange P).left ⊓ (exchange P).right = P.left ⊓ P.right
  rw [exchange_left,exchange_right,inf_comm]

theorem register_core : (register P).ideal = P.ideal := by
  unfold register
  split
  · rfl
  · exact exchange_core P

theorem register_crossed (he : P.χ P.F.w = Pfaffian.value S.rows)
    (hd : S.rows.sum % 2 = 0) (hv : ∀ a ∈ S.rows, a % 2 = 0)
    (ho : ¬Even (S.rows.sum / 4)) :
    (register P).left = P.right ∧ (register P).right = P.left := by
  rw [register_switch P (mt (register_iff P he hd hv).mp ho),exchange_left,exchange_right]
  trivial

end BMSZ.Counting.RealMatrix.QuaternionOrientation
