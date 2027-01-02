import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFConjugateCompare
import CombUnipotent.Unitary.UFConjugateLimit

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {G V ι : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι]

/-- After translation each scaled derivative norm tends to the transformed coordinate. -/
theorem frequency_conjugate_transport
    (U : G →* (V ≃ₗᵢ[ℂ] V)) (b : G → ι → ι → ℝ) (ξ : ι → ℝ)
    (y : ℕ → G → ι → V) (u : ℕ → V) (hu : ∀ n, ‖u n‖ = 1)
    (he : ∀ i, Tendsto (fun n : ℕ => y n 1 i - (Complex.I * ((ξ i) : ℂ)) • u n) atTop (𝓝 (0)))
    (ht : ∀ n g j, y n g j = U g (∑ i, (b g j i : ℂ) • y n 1 i)) (g : G) (j : ι) :
    Tendsto (fun n : ℕ => ‖y n g j‖) atTop (𝓝 (|(∑ i, b g j i * ξ i)|)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim := (frequency_conjugate_limit (b g j) ξ (fun n => y n 1) u he).norm
  rw [norm_zero] at hlim
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  rw [ht n g j]
  exact frequency_conjugate_compare (b g j) ξ (U g) (y n 1) (u n) (hu n)

end BMSZ.Theory.Paper.JAMS
