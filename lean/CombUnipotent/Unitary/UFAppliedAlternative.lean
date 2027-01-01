import CombUnipotent.Unitary.UFTestLower
import CombUnipotent.Unitary.UFAppliedRestrict
import CombUnipotent.Unitary.UFAppliedRadius
import CombUnipotent.Unitary.UFDyadicAlternative
import CombUnipotent.Unitary.UFTestModel
import CombUnipotent.Unitary.UFFixedModel
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {G V W : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The polynomial estimate or normalized dyadic witnesses for the given projection. -/
theorem compactTestNorm_dyadic (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hp : P ≠ 0) (hirr : ∀ N : Submodule ℂ V, IsClosed (N : Set V) → (∀ g : G, ∀ v : V, v ∈ N → U g v ∈ N) → N = ⊥ ∨ N = ⊤) (j : W →ₗᵢ[ℝ] V) (L : W → ℝ) (hB : ∀ R : ℝ, 1 ≤ R → compactApproxAt j (compactTestNorm U P H a) L R) (hL : ∀ v, 0 ≤ L v) (hLS : ∀ (b : ℝ) (v : W), 0 < b → L (b • v) = b * L v) : polynomialTest (compactTestNorm U P H a ∘ j) L ∨ ∃ c : ℕ → ℕ, (∀ n, dyadicTest (compactTestNorm U P H a ∘ j) L n (c n)) ∧ (∀ n m, dyadicTest (compactTestNorm U P H a ∘ j) L n m → c n ≤ m) ∧ ∃ (n : ℕ → ℕ) (w : ℕ → W), (∀ i, i ≤ n i) ∧ Tendsto (fun i => ((2 : ℝ)^(n i))⁻¹) atTop (𝓝 0) ∧ (∀ i, ‖w i‖ = 1 ∧ ((2 : ℝ)^(n i))⁻¹ * L (w i) ≤ 2 ∧ (2 : ℝ)^(c (n i)) * (compactTestNorm U P H a ∘ j) (w i) < ((2 : ℝ)^i)⁻¹) ∧ (∀ (i : ℕ) (v : W), ‖v‖ ≤ (2 : ℝ)^(c (n i)) * (compactTestNorm U P H a ∘ j) v + ((2 : ℝ)^(n i))⁻¹ * L v) := by
  apply dyadic_alternative (compactTestNorm U P H a ∘ j) L
  · intro v
    exact compactTestNorm_nonneg U P H a hH ha hc (j v)
  · exact hL
  · intro b v hb
    exact compactTestNorm_comp_real_smul U P H a j b v hb
  · exact hLS
  · exact compactTestNorm_radius U P H a hH ha hc hp hirr j L hB

end BMSZ.Theory.Paper.JAMS
