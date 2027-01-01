import CombUnipotent.Unitary.UFDyadicSmall
import CombUnipotent.Unitary.UFDyadicLarge
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The two-term comparison holds for every vector. -/
theorem dyadicTest_all_vectors (p L : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hL : ∀ v, 0 ≤ L v) (n m : ℕ) (h : dyadicTest p L n m) (v : V) : ‖v‖ ≤ (2 : ℝ)^m * p v + ((2 : ℝ)^n)⁻¹ * L v := by
  by_cases hv : L v ≤ (2 : ℝ) ^ n * ‖v‖
  · exact dyadicTest_low p L hL n m h v hv
  · exact dyadicTest_high p L hp n m v (not_le.mp hv)

end BMSZ.Theory.Paper.JAMS
