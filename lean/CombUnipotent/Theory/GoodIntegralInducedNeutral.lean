import CombUnipotent.Theory.GoodIntegralInducedRows
import CombUnipotent.Theory.GoodIntegralInducedBlock

/-! # Doubling and cancelling the absolute weights in the defining representation -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.OpenCell.Compact ClassicalGroup
open scoped Classical

namespace Induced
open Neutral InductionParameter

theorem full_spectrum (xs : DualPart) :
    ((xs.flatMap Neutral.spectrum).map Int.natAbs).Perm
      (Neutral.parameter xs ++ Neutral.parameter xs ++ List.replicate (xs.sum%2) 0) := by
  apply ((half_neutral xs).map Int.natAbs).trans
  rw [List.map_append,List.map_replicate]
  exact (abs_reflect _).append_right _

/-- Both complete strings contribute the same absolute weights.
The final zero in odd dimension cancels without being divided by two. -/
theorem absolute (s : Kind) (k : ℕ) (xs : DualPart) :
    ((linear s k ++ values xs).map Int.natAbs).Perm (Neutral.parameter (rows s k xs)) := by
  have h := (full_spectrum (rows s k xs)).symm.trans
    (((rows_perm s k xs).flatMap_right Neutral.spectrum).map Int.natAbs)
  rw [List.flatMap_append,List.map_append,show (rows s k xs).sum%2 = xs.sum%2 from by
    rw [rows_sum]
    omega] at h
  have h' := h.trans ((two_copies s k).append (full_spectrum xs))
  rw [List.map_append,abs_values]
  apply List.perm_iff_count.mpr
  intro n
  have t := List.perm_iff_count.mp h' n
  simp only [List.count_append] at t ⊢
  omega

end Induced
end BMSZ.Theory.GoodIntegral
