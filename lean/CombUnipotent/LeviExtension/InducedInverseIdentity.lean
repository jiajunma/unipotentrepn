import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Difference of the two inverse values as an ordered product. -/
theorem factor_inverse_sub (A : Matrix κ κ ℂ) (B : Matrix κ κ ℂ) (hab : A * B = 1) : B - 1 = -((A - 1) * B) := by rw [sub_mul, one_mul, hab, neg_sub]

end BMSZ.Theory.LeviExtension
