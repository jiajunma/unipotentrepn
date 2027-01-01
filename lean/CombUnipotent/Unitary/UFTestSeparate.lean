import CombUnipotent.Unitary.UFTestNull
import CombUnipotent.Unitary.UFTestIrreducible
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- The weighted compact test separates vectors on an irreducible unitary space. -/
theorem compactTestNorm_eq_zero (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hp : P ≠ 0) (hirr : ∀ N : Submodule ℂ V, IsClosed (N : Set V) → (∀ g : G, ∀ v : V, v ∈ N → U g v ∈ N) → N = ⊥ ∨ N = ⊤) (v : V) : compactTestNorm U P H a v = 0 ↔ v = 0 := by
  rw [compactTestNorm_zero_iff_mem U P H a hH ha hc v,
    compactTestKernel_eq_bot U P hp hirr]
  simp

end BMSZ.Theory.Paper.JAMS
