import CombUnipotent.Unitary.UFTestSeparate
import CombUnipotent.Unitary.UFTestModel
import CombUnipotent.Unitary.UFFixedModel
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {G V W : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The restricted projection test still separates vectors. -/
theorem compactTestNorm_comp_eq_zero
    (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ)
    (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hp : P ≠ 0)
    (hirr : ∀ N : Submodule ℂ V, IsClosed (N : Set V) →
      (∀ g : G, ∀ v : V, v ∈ N → U g v ∈ N) → N = ⊥ ∨ N = ⊤)
    (j : W →ₗᵢ[ℝ] V) (v : W) :
    (compactTestNorm U P H a ∘ j) v = 0 ↔ v = 0 := by
  change compactTestNorm U P H a (j v) = 0 ↔ v = 0
  rw [compactTestNorm_eq_zero U P H a hH ha hc hp hirr]
  constructor
  · intro h
    apply j.injective
    rw [map_zero]
    exact h
  · rintro rfl
    exact map_zero j

end BMSZ.Theory.Paper.JAMS
