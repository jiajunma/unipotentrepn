import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import CombUnipotent.Unitary.UFIndexNorm
import CombUnipotent.Unitary.UFIndexQuotient
import CombUnipotent.Unitary.UFIndexUnits
import CombUnipotent.Unitary.UFIndexScale
import CombUnipotent.Unitary.UFIndexPass
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Classical Topology InnerProductSpace

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Normalize the first output without ever differentiating an error term. -/
theorem rayleigh_sequence_transfer (b : ℕ → V → ℝ) (D : ℕ → V →ₗ[ℝ] V) (I : V →ₗᵢ[ℝ] V) (x : ℕ → V) (z : ℕ → V) (v : ℕ → V) (α : ℝ) (β : ℝ) (hα : 0 < α) (hv : ∀ n, ‖v n‖ = 1) (hx : Tendsto (fun n : ℕ => x n - α • v n) atTop (𝓝 0)) (hz : Tendsto (fun n : ℕ => z n - β • v n) atTop (𝓝 0)) (hd : Tendsto (fun n : ℕ => D n (x n) - I (z n)) atTop (𝓝 0)) (hs : ∀ n (t : ℝ) (y : V), b n (t • y) = |t| * b n y) (hb : Tendsto (fun n : ℕ => b n (x n)) atTop (𝓝 0)) : (∀ᶠ n in atTop, ‖rayleighUnit (x n)‖ = 1) ∧ Tendsto (fun n : ℕ => b n (rayleighUnit (x n))) atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => D n (rayleighUnit (x n)) - (β / α) • I (rayleighUnit (x n))) atTop (𝓝 0) := by
  have hn := rayleigh_sequence_norm x v α hα hv hx
  have hr := rayleigh_sequence_quotient D I x z v α β hα hx hz hd
  exact ⟨rayleigh_sequence_units x α hα hn, rayleigh_sequence_scale b x α hα hn hs hb, rayleigh_sequence_pass D I x α β hα hn hr⟩

end BMSZ.Theory.Paper.JAMS
