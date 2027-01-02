import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import CombUnipotent.Unitary.UFIndexBound
import CombUnipotent.Unitary.UFIndexNorm
import CombUnipotent.Unitary.UFIndexUnits
import CombUnipotent.Unitary.UFIndexScale
import CombUnipotent.Unitary.UFIndexTransfer
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Classical Topology InnerProductSpace

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One normalized output realizes the quotients for every prescribed label. -/
theorem rayleigh_sequence_family (b : ℕ → V → ℝ) (D : J → ℕ → V →ₗ[ℝ] V) (I : V →ₗᵢ[ℝ] V) (x : ℕ → V) (z : J → ℕ → V) (v : ℕ → V) (α : ℝ) (β : J → ℝ) (hα : 0 < α) (hv : ∀ n, ‖v n‖ = 1) (hx : Tendsto (fun n : ℕ => x n - α • v n) atTop (𝓝 0)) (F : Finset J) (hz : ∀ j ∈ F, Tendsto (fun n : ℕ => z j n - β j • v n) atTop (𝓝 0)) (hd : ∀ j ∈ F, Tendsto (fun n : ℕ => D j n (x n) - I (z j n)) atTop (𝓝 0)) (hs : ∀ n (t : ℝ) (y : V), b n (t • y) = |t| * b n y) (hp : ∀ i x, 0 ≤ b i x) (K : ℝ) (hv0 : Tendsto (fun n : ℕ => b n (v n)) atTop (𝓝 0)) (hK : ∀ᶠ n in atTop, b n (x n) ≤ K * b n (v n)) : (∀ᶠ n in atTop, ‖rayleighUnit (x n)‖ = 1) ∧ Tendsto (fun n : ℕ => b n (rayleighUnit (x n))) atTop (𝓝 0) ∧ ∀ j ∈ F, Tendsto (fun n : ℕ => D j n (rayleighUnit (x n)) - (β j / α) • I (rayleighUnit (x n))) atTop (𝓝 0) := by
  have hb := rayleigh_sequence_bound b x v K hp hv0 hK
  have hn := rayleigh_sequence_norm x v α hα hv hx
  refine ⟨rayleigh_sequence_units x α hα hn,
    rayleigh_sequence_scale b x α hα hn hs hb, ?_⟩
  intro j hj
  exact (rayleigh_sequence_transfer b (D j) I x (z j) v α (β j) hα hv hx
    (hz j hj) (hd j hj) hs hb).2.2

end BMSZ.Theory.Paper.JAMS
