import CombUnipotent.Unitary.UFDyadicJump
import CombUnipotent.Unitary.UFDyadicUnit
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Each threshold has a later scale and a normalized vector. -/
theorem dyadic_bad_scale (p L : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hpS : ∀ (a : ℝ) (v : V), 0 < a → p (a • v) = a * p v) (hLS : ∀ (a : ℝ) (v : V), 0 < a → L (a • v) = a * L v) (c : ℕ → ℕ) (hc : ∀ n : ℕ, dyadicTest p L n (c n)) (hmin : ∀ n m : ℕ, dyadicTest p L n m → c n ≤ m) (hf : ¬ polynomialTest p L) (i : ℕ) : ∃ n : ℕ, i ≤ n ∧ ∃ w : V, ‖w‖ = 1 ∧ ((2 : ℝ)^n)⁻¹ * L w ≤ 2 ∧ (2 : ℝ)^(c n) * p w < ((2 : ℝ)^i)⁻¹ := by
  obtain ⟨n, hin, hj⟩ := dyadic_large_jump p L hp c hc hf i
  exact ⟨n, hin, dyadic_normalized_witness p L hp hpS hLS c hmin n i hj⟩

end BMSZ.Theory.Paper.JAMS
