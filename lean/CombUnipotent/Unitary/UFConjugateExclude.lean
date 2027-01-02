import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFConjugateLower
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {G V ι : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι]

/-- A shrinking conjugation excludes this family of approximate frequencies. -/
theorem frequency_conjugate_exclude [CompleteSpace V] (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hm : ∀ g h, H (g*h) ≤ H g * H h) (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) (y : ℕ → G → ι → V) (u : ℕ → V) (hu : ∀ n, ‖u n‖ = 1) (ξ : ι → ℝ) (b : G → ι → ι → ℝ) (hp : Tendsto (fun n : ℕ => C n * compactTestNorm U P H a (u n)) atTop (𝓝 (0))) (he : ∀ i, Tendsto (fun n : ℕ => y n 1 i - (Complex.I * ((ξ i) : ℂ)) • u n) atTop (𝓝 (0))) (ht : ∀ n g j, y n g j = U g (∑ i, (b g j i : ℂ) • y n 1 i)) (htest : ∀ n g (r : ℝ), 0 ≤ r → (∀ j, ‖y n g j‖ ≤ r) → 1 ≤ C n * compactTestNorm U P H a (U g (u n)) + r) (hs : ∃ g : G, ∀ j, |(∑ i, b g j i * ξ i)| < 1 / 2) : False := by
  obtain ⟨g, hg⟩ := hs
  obtain ⟨j, hj⟩ := frequency_conjugate_lower U P H a hH ha hc hm C hC y u hu ξ b hp he ht htest g
  linarith [hg j]

end BMSZ.Theory.Paper.JAMS
