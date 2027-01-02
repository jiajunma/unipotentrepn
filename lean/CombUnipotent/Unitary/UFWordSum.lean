import CombUnipotent.Unitary.UFWordTerm
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The finite sum tends to the degree symbol with a common phase. -/
theorem frequency_word_sum
    (D : ℕ → ι → V →ₗ[ℂ] V) (u : ℕ → V) (h : ℕ → ℝ) (ξ : ι → ℝ) (r : ℕ)
    (F : Finset τ) (w : τ → List ι) (c : τ → ℂ) (hz : Tendsto h atTop (𝓝 0))
    (hj : ∀ t ∈ F, (w t).length ≤ r)
    (hc : ∀ a : List ι, a.length ≤ r →
      Tendsto (fun n : ℕ => ⟪u n, frequencyWord (fun i => (h n : ℂ) • D n i) (a) (u n)⟫_ℂ)
        atTop (𝓝 (Complex.I ^ (a).length * frequencySymbol ξ (a)))) :
    Tendsto (fun n : ℕ => (∑ t ∈ F, (c t) * ((h n : ℂ) ^ (r - (w t).length) * ⟪u n, frequencyWord (fun i => (h n : ℂ) • D n i) (w t) (u n)⟫_ℂ))) atTop (𝓝 (Complex.I ^ r * (∑ t ∈ F, (if (w t).length = r then (c t) * frequencySymbol ξ (w t) else 0)))) := by
  rw [Finset.mul_sum]
  apply tendsto_finsetSum F
  intro t ht
  exact frequency_word_term D u h ξ r (w t) (c t) hz (hj t ht) (hc (w t) (hj t ht))

end BMSZ.Theory.Paper.JAMS
