import CombUnipotent.LeviExtension.InducedHomeLeft
import CombUnipotent.LeviExtension.InducedHomeRight
import CombUnipotent.LeviExtension.InducedHomeContinuous
import CombUnipotent.LeviExtension.InducedHomeInverse
import CombUnipotent.LeviExtension.InducedHomeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Continuous readings and group cancellation give the product homeomorphism. -/
theorem levi_home_assemble [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E] (L : Subgroup H) (P : Subgroup H) (w : E → H) (r : P → E) (cw : Continuous w) (cr : Continuous r) (h : ∀ (g : L) (a : E), g.val * w a ∈ P) (k : ∀ p : P, p.val * (w (r p))⁻¹ ∈ L) (j : ∀ (g : L) (a : E) (hy : g.val * w a ∈ P), r ⟨g.val * w a, hy⟩ = a) : ∃ q : L × E ≃ₜ P, ∀ x, (q x).val = x.1.val * w x.2 := by
  refine ⟨{
    toFun := fun x => ⟨x.1.val * w x.2, h x.1 x.2⟩
    invFun := fun p => (⟨p.val * (w (r p))⁻¹, k p⟩, r p)
    left_inv := levi_home_left L P w r h k j
    right_inv := levi_home_right L P w r h k
    continuous_toFun := levi_home_continuous L P w r cw h
    continuous_invFun := levi_home_inverse L P w r cw cr k
  }, ?_⟩
  intro x
  rfl

end BMSZ.Theory.LeviExtension
