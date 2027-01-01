import CombUnipotent.Unitary.UFDyadicMinimum
import CombUnipotent.Unitary.UFDyadicSequence
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Fixed-radius bounds give a polynomial estimate or the full dyadic witness sequence. -/
theorem dyadic_alternative (p L : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hL : ∀ v, 0 ≤ L v) (hpS : ∀ (a : ℝ) (v : V), 0 < a → p (a • v) = a * p v) (hLS : ∀ (a : ℝ) (v : V), 0 < a → L (a • v) = a * L v) (h : ∀ R : ℝ, 1 ≤ R → ∃ A : ℝ, ∀ v : V, L v ≤ R * ‖v‖ → ‖v‖ ≤ A * p v) : polynomialTest p L ∨ ∃ c : ℕ → ℕ, (∀ n, dyadicTest p L n (c n)) ∧ (∀ n m, dyadicTest p L n m → c n ≤ m) ∧ ∃ (n : ℕ → ℕ) (w : ℕ → V), (∀ i, i ≤ n i) ∧ Tendsto (fun i => ((2 : ℝ)^(n i))⁻¹) atTop (𝓝 0) ∧ (∀ i, ‖w i‖ = 1 ∧ ((2 : ℝ)^(n i))⁻¹ * L (w i) ≤ 2 ∧ (2 : ℝ)^(c (n i)) * p (w i) < ((2 : ℝ)^i)⁻¹) ∧ (∀ (i : ℕ) (v : V), ‖v‖ ≤ (2 : ℝ)^(c (n i)) * p v + ((2 : ℝ)^(n i))⁻¹ * L v) := by
  classical
  by_cases hf : polynomialTest p L
  · exact Or.inl hf
  · obtain ⟨c, hc, hmin⟩ := dyadicTest_minimum p L hp h
    exact Or.inr ⟨c, hc, hmin, dyadic_witness_sequence p L hp hL hpS hLS c hc hmin hf⟩

end BMSZ.Theory.Paper.JAMS
