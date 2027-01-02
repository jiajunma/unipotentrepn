import CombUnipotent.Unitary.UFWordLimit
import CombUnipotent.Unitary.UFWordSkew
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The scaled words obey the ordered expectation limit. -/
theorem frequency_word_converge (D : ℕ → ι → V →ₗ[ℂ] V) (u : ℕ → V) (h : ℕ → ℝ) (ξ : ι → ℝ) (r : ℕ) (hs : ∀ n i x y, ⟪x, D n i y⟫_ℂ = -⟪D n i x, y⟫_ℂ) (hu : ∀ n, ‖u n‖ = 1) (he : ∀ i, Tendsto (fun n : ℕ => (fun n : ℕ => fun i => (h n : ℂ) • D n i) n i (u n) - (Complex.I * (ξ i : ℂ)) • u n) atTop (𝓝 (0))) (hb : ∀ a : List ι, a.length < r → ∃ C : ℝ, ∀ n, ‖frequencyWord (fun i => (h n : ℂ) • D n i) (a) (u n)‖ ≤ C) : ∀ a : List ι, a.length ≤ r → Tendsto (fun n : ℕ => ⟪u n, frequencyWord (fun i => (h n : ℂ) • D n i) (a) (u n)⟫_ℂ) atTop (𝓝 (Complex.I ^ (a).length * frequencySymbol ξ (a))) := by
  exact frequency_word_limit (fun n : ℕ => fun i => (h n : ℂ) • D n i) u ξ r (frequency_word_skew D h hs) hu he hb

end BMSZ.Theory.Paper.JAMS
