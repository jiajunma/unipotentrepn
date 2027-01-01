import CombUnipotent.Unitary.UFAppliedUniform
import CombUnipotent.Unitary.UFTestModel
import CombUnipotent.Unitary.UFFixedModel
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {G V W : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The zero derivative case has polynomial exponent zero. -/
theorem compactTestNorm_polynomial_zero (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hp : P ≠ 0) (hirr : ∀ N : Submodule ℂ V, IsClosed (N : Set V) → (∀ g : G, ∀ v : V, v ∈ N → U g v ∈ N) → N = ⊥ ∨ N = ⊤) (j : W →ₗᵢ[ℝ] V) (L : W → ℝ) (h0 : ∀ w, L w = 0) (hB : compactApproxAt j (compactTestNorm U P H a) L 1) : polynomialTest (compactTestNorm U P H a ∘ j) L := by
  obtain ⟨A, hApos, hA⟩ :=
    compactTestNorm_no_derivatives U P H a hH ha hc hp hirr j L h0 hB
  refine ⟨A, hApos, 0, ?_⟩
  intro R hR v hv
  simpa only [pow_zero, mul_one] using hA v

end BMSZ.Theory.Paper.JAMS
