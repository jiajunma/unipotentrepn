import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Matrix inversion is continuous at one. -/
theorem factor_inverse_continuous_one (ι : Type) [Fintype ι] [DecidableEq ι] : ContinuousAt Inv.inv (1 : Matrix ι ι ℂ) := by
  apply continuousAt_matrix_inv
  rw [Matrix.det_one]
  exact (differentiableAt_inverse (𝕜 := ℝ) (x := (1 : ℂ)) isUnit_one).continuousAt

end BMSZ.Theory.LeviExtension
