import CombUnipotent.Unitary.UFTestLower
import CombUnipotent.Unitary.UFTestSeparate
import CombUnipotent.Unitary.UFAppliedReal
import CombUnipotent.Unitary.UFAppliedCont
import CombUnipotent.Unitary.UFFixedRadii
import CombUnipotent.Unitary.UFTestModel
import CombUnipotent.Unitary.UFFixedModel
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {G V W : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The finite-image hypothesis supplies fixed-radius bounds for the actual test. -/
theorem compactTestNorm_radius (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hp : P ≠ 0) (hirr : ∀ N : Submodule ℂ V, IsClosed (N : Set V) → (∀ g : G, ∀ v : V, v ∈ N → U g v ∈ N) → N = ⊥ ∨ N = ⊤) (j : W →ₗᵢ[ℝ] V) (L : W → ℝ) (hB : ∀ R : ℝ, 1 ≤ R → compactApproxAt j (compactTestNorm U P H a) L R) : ∀ R : ℝ, 1 ≤ R → ∃ A : ℝ, ∀ w : W, L w ≤ R * ‖w‖ → ‖w‖ ≤ A * (compactTestNorm U P H a ∘ j) w := by
  exact compact_image_all_radii j (compactTestNorm U P H a)
    (fun v => compactTestNorm_nonneg U P H a hH ha hc v)
    (fun v hv => (compactTestNorm_eq_zero U P H a hH ha hc hp hirr v).mp hv)
    (compactTestNorm_continuous U P H a hH ha hc)
    (fun b v hb => compactTestNorm_real_smul U P H a b v hb)
    L hB

end BMSZ.Theory.Paper.JAMS
