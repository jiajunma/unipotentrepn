import CombUnipotent.Theory.GoodIntegralInducedSpectrum

/-! # Both halves of the shifted linear block -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.OpenCell.Compact ClassicalGroup
open scoped Classical

namespace Induced
open Neutral InductionParameter

theorem half_shift (k : ℕ) :
    ((Neutral.spectrum (k+2) ++ Neutral.spectrum k).map Int.natAbs).Perm
      ((lifted (k+1)).map Int.natAbs ++ (lowered (k+1)).map Int.natAbs) := by
  rw [last_weight (k+1),lowered_last,List.map_append,List.map_append,List.map_append,
    List.append_assoc,Nat.cast_add,Nat.cast_one]
  exact List.Perm.append_left _ List.perm_append_comm

theorem two_copies (s : Kind) (k : ℕ) :
    (((block s k).flatMap Neutral.spectrum).map Int.natAbs).Perm
      ((linear s k).map Int.natAbs ++ (linear s k).map Int.natAbs) := by
  cases k with
  | zero => exact List.Perm.refl _
  | succ k =>
    have e : (if k = 0 then [] else [k] : List ℕ).flatMap Neutral.spectrum = Neutral.spectrum k := by
      split
      · subst k
        rfl
      simp
    have t : (((k+2) :: (if k = 0 then [] else [k])).flatMap Neutral.spectrum).map Int.natAbs =
        (Neutral.spectrum (k+2) ++ Neutral.spectrum k).map Int.natAbs := by rw [List.flatMap_cons,e]
    cases s <;> simp only [block,reduceCtorEq,or_self,or_true,true_or,ite_true,ite_false,
      t,linear,shift]
    all_goals first
      | exact (half_shift k).trans (List.Perm.append_left _ (absolute_shift (k+1)))
      | exact (half_shift k).trans (List.Perm.append_right _ (absolute_shift (k+1)).symm)
      | simp [List.map_append]

end Induced
end BMSZ.Theory.GoodIntegral
