import CombUnipotent.Unitary.UFWordEquation
import CombUnipotent.Unitary.UFWordConverge
import CombUnipotent.Unitary.UFWordSum
import CombUnipotent.Unitary.UFWordCancel
import CombUnipotent.Unitary.UFWordPositive
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A scalar word identity forces the degree symbol to vanish at the limiting frequencies. -/
theorem frequency_word_symbol (D : ℕ → ι → V →ₗ[ℂ] V) (u : ℕ → V) (h : ℕ → ℝ) (ξ : ι → ℝ) (r : ℕ) (hr : 0 < r) (F : Finset τ) (w : τ → List ι) (c : τ → ℂ) (b : ℂ) (hs : ∀ n i x y, ⟪x, D n i y⟫_ℂ = -⟪D n i x, y⟫_ℂ) (hu : ∀ n, ‖u n‖ = 1) (hz : Tendsto h atTop (𝓝 0)) (he : ∀ i, Tendsto (fun n : ℕ => (fun n : ℕ => fun i => (h n : ℂ) • D n i) n i (u n) - (Complex.I * (ξ i : ℂ)) • u n) atTop (𝓝 (0))) (hb : ∀ a : List ι, a.length < r → ∃ C : ℝ, ∀ n, ‖frequencyWord (fun i => (h n : ℂ) • D n i) (a) (u n)‖ ≤ C) (hj : ∀ t ∈ F, (w t).length ≤ r) (hid : ∀ n, (∑ t ∈ F, c t • frequencyWord (D n) (w t) (u n)) = b • (u n)) : (∑ t ∈ F, (if (w t).length = r then (c t) * frequencySymbol ξ (w t) else 0)) = 0 := by
  have hc := frequency_word_converge D u h ξ r hs hu he hb
  have hsum := frequency_word_sum D u h ξ r F w c hz hj hc
  have hlim : Tendsto (fun n : ℕ => (h n : ℂ) ^ r * b) atTop (𝓝 (0 : ℂ)) := by
    simpa only [zero_mul] using (frequency_word_positive h hz r hr).mul_const b
  refine frequency_word_cancel r _ _ hsum ?_
  simp_rw [frequency_word_equation D u h r F w c b hu hj hid]
  exact hlim

end BMSZ.Theory.Paper.JAMS
