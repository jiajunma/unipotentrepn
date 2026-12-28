import CombUnipotent.Theory.GoodIntegralInducedNeutral

/-! # The joined Harish-Chandra character in all six types -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.OpenCell.Compact ClassicalGroup
open scoped Classical

namespace Induced
open Neutral InductionParameter

theorem joined_squares (s : Kind) (k : ℕ) (xs : DualPart) :
    ((Center.point (linear s k) ++ Center.point (values xs)).map (· ^ 2)).Perm
      ((Center.point (values (rows s k xs))).map (· ^ 2)) := by
  have e : Center.point (linear s k) ++ Center.point (values xs) =
      Center.point (linear s k ++ values xs) := List.map_append.symm
  rw [e,squared,squared,abs_values]
  exact (absolute s k xs).map _

theorem joined_center {σ : RootDensity.Signature} {Z R : Type} (C : Center σ Z R)
    (s : Kind) (k : ℕ) (xs : DualPart) :
    C.eval (Center.point (linear s k) ++ Center.point (values xs)) =
      C.character (rows s k xs) := by
  funext z
  exact congrArg (C.value z) (Multiset.coe_eq_coe.mpr (joined_squares s k xs))

end Induced
end BMSZ.Theory.GoodIntegral
