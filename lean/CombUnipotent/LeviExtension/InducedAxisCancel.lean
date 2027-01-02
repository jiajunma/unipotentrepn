import CombUnipotent.LeviExtension.InducedAxisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- A left inverse agrees with a given right inverse. -/
theorem levi_action_cancel (d r : Matrix κ κ ℂ) (hd : d * r = 1) (y : Matrix κ κ ℂ) (hy : y * d = 1) : y = r := by
  calc
    y = y * (d * r) := by rw [hd, mul_one]
    _ = (y * d) * r := by rw [← mul_assoc]
    _ = r := by rw [hy, one_mul]

end BMSZ.Theory.LeviExtension
