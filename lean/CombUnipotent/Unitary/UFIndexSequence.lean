import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import CombUnipotent.Unitary.UFSelectionPositive
import CombUnipotent.Unitary.UFIndexExtract

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Classical Topology InnerProductSpace

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The first expectation lower bound survives on a common sequence for the entire family. -/
theorem rayleigh_sequence_positive [DecidableEq J] (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (F : Finset J) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hp : ∀ i x, 0 ≤ b i x) (ha : ∀ i x y, b i (x + y) ≤ b i x + b i y) (hs : ∀ i (s : ℝ) (x : V), b i (s • x) = |s| * b i x) (hT : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T j i x‖ ≤ M * ‖x‖) (hB : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, b i (T j i x) ≤ K * b i x) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (hc : ∀ k ∈ F, ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T k i (T j i x) - T j i (T k i x)‖ ≤ e i * ‖x‖) (hS : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x y, ⟪T j i x, y⟫_ℝ = ⟪x, T j i y⟫_ℝ) (j₀ : J) (hj₀ : j₀ ∈ F) (c : ℝ) (w : ℕ → V) (hwn : ∀ i, ‖w i‖ = 1) (hwb : Tendsto (fun i => b i (w i)) atTop (𝓝 0)) (hpos : ∃ m, ∀ i, m ≤ i → c ≤ ⟪T j₀ i (w i), w i⟫_ℝ) : ∃ a : J → ℝ, c ≤ a j₀ ∧ ∃ (k : ℕ → ℕ) (u : ℕ → V), StrictMono k ∧ Tendsto k atTop atTop ∧ (∀ n, ‖u n‖ = 1) ∧ Tendsto (fun n : ℕ => b (k n) (u n)) atTop (𝓝 0) ∧ (∀ j ∈ F, Tendsto (fun n : ℕ => T j (k n) (u n) - a j • u n) atTop (𝓝 0)) := by
  obtain ⟨a, hfirst, hlist⟩ := rayleigh_joint_positive b T F N M K hM hK hp ha hs hT hB e he hc hS j₀ hj₀ c w hwn hwb hpos
  exact ⟨a, hfirst, rayleigh_sequence_extract b T F a hp hlist⟩

end BMSZ.Theory.Paper.JAMS
