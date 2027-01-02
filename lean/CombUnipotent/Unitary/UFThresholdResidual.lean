import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The positive step comparison at the chosen accuracy bounds the norm. -/
theorem rayleigh_threshold_residual (t η r : ℝ) (ht : 0 < t) (hη : 0 < η) (hr : 0 ≤ r) (h : t * r ^ 2 ≤ 4 * (t * η ^ 2 / 4)) : r ≤ η := by
  have h' : t * r ^ 2 ≤ t * η ^ 2 := by linarith
  have h'' : r ^ 2 ≤ η ^ 2 := le_of_mul_le_mul_left h' ht
  exact (sq_le_sq₀ hr hη.le).mp h''

end BMSZ.Theory.Paper.JAMS
