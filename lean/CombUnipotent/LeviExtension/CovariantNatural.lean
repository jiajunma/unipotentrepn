import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.CovariantEvaluation

/-! # Evaluation commutes with maps on the coefficient space -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Postcomposition with an intertwiner preserves regular covariance
and induces the original map on values. -/
theorem covariant_natural {W : Type} [AddCommGroup W] [Module ℂ W]
    (hl : H ≤ levi s E) (D : H → End ℂ U) (D' : H → End ℂ W)
    (L : U →ₗ[ℂ] W) (hL : ∀ h u, L (D h u) = D' h (L u))
    (x : covariantModule hE hl D) :
    ∃ y : covariantModule hE hl D', (∀ g, y.val g = L (x.val g)) ∧
      covariantEvaluation hE hl D' y = L (covariantEvaluation hE hl D x) := by
  refine ⟨⟨_, regular_post x.prop.1 L, ?_⟩, fun _ ↦ rfl, rfl⟩
  intro g h
  exact (congrArg L (x.prop.2 g h)).trans (hL h _)

end BMSZ.Theory.LeviExtension.CompactBase
