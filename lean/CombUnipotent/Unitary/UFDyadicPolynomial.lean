import CombUnipotent.Unitary.UFDyadicScale
import CombUnipotent.Unitary.UFDyadicCoefficient
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Bounded jumps yield the polynomial estimate at all real radii. -/
theorem polynomialTest_of_bounded_jumps (p L : V → ℝ) (hp : ∀ v, 0 ≤ p v) (c : ℕ → ℕ) (hc : ∀ n : ℕ, dyadicTest p L n (c n)) (B : ℕ) (hb : ∀ n : ℕ, c (n+1) ≤ c n + B) : polynomialTest p L := by
  refine ⟨(2 : ℝ) ^ (c 0 + B), ?_, B, ?_⟩
  · positivity
  · intro R hR v hLv
    obtain ⟨n, hRn, hnR⟩ := dyadic_radius R hR
    have hL2 : L v ≤ (2 : ℝ) ^ n * ‖v‖ :=
      le_trans hLv (mul_le_mul_of_nonneg_right hRn (norm_nonneg v))
    have h1 := hc n v hL2
    have h2 := dyadic_exponent_cost c B hb n R hnR
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (hp v))

end BMSZ.Theory.Paper.JAMS
