import CombUnipotent.LeviExtension.InducedInverseIdentity
import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Factor the difference quotient without commuting matrices. -/
theorem factor_inverse_difference (F : ℝ → Matrix κ κ ℂ) (J : ℝ → Matrix κ κ ℂ) (h0 : F 0 = 1) (h1 : J 0 = 1) (t : ℝ) (ht : F t * J t = 1) : factorDifference J t = -(factorDifference F t * J t) := by
  simp only [factorDifference, h0, h1]
  rw [factor_inverse_sub (F t) (J t) ht, smul_neg, Matrix.smul_mul]

end BMSZ.Theory.LeviExtension
