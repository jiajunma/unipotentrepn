import CombUnipotent.CountingProof.ReplaceClassical
import CombUnipotent.CountingProof.IntegralWeyl
import CombUnipotent.CountingProof.DualCartanFrame

/-! # The labels of the good and bad dual factors in (6.14) and (6.15)
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots

/-- The cover in odd rank moves off the good factor. -/
def goodFamily (r : ℕ) : Family → Family
  | .cover => if r % 2 = 1 then .A else .cover
  | f => f

/-- The bad orthogonal factor has no residual line. -/
def badFamily (r : ℕ) : Family → Family
  | .A => if r % 2 = 1 then .cover else .A
  | .classical s => .classical (Standard.badKind s)
  | f => f

theorem good_label (r : ℕ) (f : Family) :
    formKind (goodFamily r f) = formKind f ∧
    residualDim (goodFamily r f) = residualDim f ∧
    ambient (goodFamily r f) = ambient f ∧
    (goodFamily r f = .AH ↔ f = .AH) := by
  cases f with
  | cover => by_cases h : r % 2 = 1 <;> simp [goodFamily, h, formKind, residualDim, ambient]
  | _ => simp [goodFamily]

theorem bad_label (r : ℕ) (f : Family) :
    formKind (badFamily r f) = formKind f ∧
    residualDim (badFamily r f) = 0 ∧
    ambient (badFamily r f) = badType f ∧
    (badFamily r f = .AH ↔ f = .AH) := by
  cases f with
  | A => by_cases h : r % 2 = 1 <;> simp [badFamily, h, formKind, residualDim, ambient, badType]
  | classical s => cases s <;> simp [badFamily, Standard.badKind, formKind, residualDim, ambient, badType]
  | _ => simp [badFamily, formKind, residualDim, ambient, badType]

end BMSZ.Counting.DualGroup
