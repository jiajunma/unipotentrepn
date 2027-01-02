import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFTestTranslate
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {G V ι : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι]

/-- The weighted test on a fixed translate is bounded by the same height multiple. -/
theorem frequency_conjugate_upper [CompleteSpace V] (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hm : ∀ g h, H (g*h) ≤ H g * H h) (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) (y : ℕ → G → ι → V) (u : ℕ → V) (htest : ∀ n g (r : ℝ), 0 ≤ r → (∀ j, ‖y n g j‖ ≤ r) → 1 ≤ C n * compactTestNorm U P H a (U g (u n)) + r) (g : G) : ∀ n (r : ℝ), 0 ≤ r → (∀ j, ‖y n g j‖ ≤ r) → 1 ≤ H g ^ a * (C n * compactTestNorm U P H a (u n)) + r := by
  intro n r hr hj
  refine le_trans (htest n g r hr hj) ?_
  have h := mul_le_mul_of_nonneg_left
    (compactTestNorm_translate U P H a hH ha hc hm g (u n)) (hC n)
  rw [mul_left_comm (C n) (H g ^ a) (compactTestNorm U P H a (u n))] at h
  exact add_le_add h le_rfl

end BMSZ.Theory.Paper.JAMS
