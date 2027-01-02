import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFConjugateFinite
import CombUnipotent.Unitary.UFConjugateTransport
import CombUnipotent.Unitary.UFConjugateUpper
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {G V ι : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι]

/-- One covector has a large coordinate after every fixed conjugation. -/
theorem frequency_conjugate_lower [CompleteSpace V] (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hm : ∀ g h, H (g*h) ≤ H g * H h) (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) (y : ℕ → G → ι → V) (u : ℕ → V) (hu : ∀ n, ‖u n‖ = 1) (ξ : ι → ℝ) (b : G → ι → ι → ℝ) (hp : Tendsto (fun n : ℕ => C n * compactTestNorm U P H a (u n)) atTop (𝓝 (0))) (he : ∀ i, Tendsto (fun n : ℕ => y n 1 i - (Complex.I * ((ξ i) : ℂ)) • u n) atTop (𝓝 (0))) (ht : ∀ n g j, y n g j = U g (∑ i, (b g j i : ℂ) • y n 1 i)) (htest : ∀ n g (r : ℝ), 0 ≤ r → (∀ j, ‖y n g j‖ ≤ r) → 1 ≤ C n * compactTestNorm U P H a (U g (u n)) + r) : ∀ g : G, ∃ j, 1 ≤ |(∑ i, b g j i * ξ i)| := by
  intro g
  refine frequency_conjugate_finite (fun n j => ‖y n g j‖)
    (fun n => H g ^ a * (C n * compactTestNorm U P H a (u n)))
    (fun j => |(∑ i, b g j i * ξ i)|) ?_ ?_ ?_ ?_
  · intro n j
    exact norm_nonneg _
  · simpa using hp.const_mul (H g ^ a)
  · intro j
    exact frequency_conjugate_transport U b ξ y u hu he ht g j
  · exact frequency_conjugate_upper U P H a hH ha hc hm C hC y u htest g

end BMSZ.Theory.Paper.JAMS
