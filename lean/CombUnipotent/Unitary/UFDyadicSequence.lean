import CombUnipotent.Unitary.UFDyadicAt
import CombUnipotent.Unitary.UFDyadicLimit
import CombUnipotent.Unitary.UFDyadicAll
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The same sequence gives small tests and a comparison for all vectors. -/
theorem dyadic_witness_sequence (p L : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hL : ∀ v, 0 ≤ L v) (hpS : ∀ (a : ℝ) (v : V), 0 < a → p (a • v) = a * p v) (hLS : ∀ (a : ℝ) (v : V), 0 < a → L (a • v) = a * L v) (c : ℕ → ℕ) (hc : ∀ n : ℕ, dyadicTest p L n (c n)) (hmin : ∀ n m : ℕ, dyadicTest p L n m → c n ≤ m) (hf : ¬ polynomialTest p L) : ∃ (n : ℕ → ℕ) (w : ℕ → V), (∀ i, i ≤ n i) ∧ Tendsto (fun i => ((2 : ℝ)^(n i))⁻¹) atTop (𝓝 0) ∧ (∀ i, ‖w i‖ = 1 ∧ ((2 : ℝ)^(n i))⁻¹ * L (w i) ≤ 2 ∧ (2 : ℝ)^(c (n i)) * p (w i) < ((2 : ℝ)^i)⁻¹) ∧ (∀ (i : ℕ) (v : V), ‖v‖ ≤ (2 : ℝ)^(c (n i)) * p v + ((2 : ℝ)^(n i))⁻¹ * L v) := by
  classical
  choose n hn using fun i : ℕ => dyadic_bad_scale p L hp hpS hLS c hc hmin hf i
  choose w hw using fun i : ℕ => (hn i).2
  refine ⟨n, w, fun i => (hn i).1, dyadic_mesh_tendsto n (fun i => (hn i).1), fun i => hw i, ?_⟩
  intro i v
  exact dyadicTest_all_vectors p L hp hL (n i) (c (n i)) (hc (n i)) v

end BMSZ.Theory.Paper.JAMS
