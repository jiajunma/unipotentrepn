import CombUnipotent.LeviExtension.OrbitChartProjection
import CombUnipotent.LeviExtension.OrbitChartInjective
import CombUnipotent.LeviExtension.OrbitChartRecover
import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection

/-! # The coordinate map q is a linear equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (T : End ℂ V) (ht : T ∈ C.p)
    {α β : Type} (u : orbit_directions C T ≃ₗ[ℂ] (α ⊕ β → ℂ))

/-- The coordinate map q is a linear equivalence. -/
theorem orbit_chart_identification
    (hp : ∀ (x : orbit_directions C T) (i : α),
      u (cartan_orbit ht x) (Sum.inl i) = u x (Sum.inl i))
    (hn : ∀ (x : orbit_directions C T) (j : β),
      u (cartan_orbit ht x) (Sum.inr j) = -u x (Sum.inr j)) :
    ∃ w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (α → ℂ),
      ∀ (x : ↥(orbit_directions C T ⊓ C.p)) (i : α),
        w x i = u (⟨x.val, x.prop.1⟩ : orbit_directions C T) (Sum.inl i) := by
  obtain ⟨q, hq⟩ := orbit_chart_projection C T u
  have hinj : Function.Injective q := orbit_chart_injective C T ht u hn q hq
  have hsurj : Function.Surjective q := orbit_chart_recover C T ht u hp hn q hq
  refine ⟨LinearEquiv.ofBijective q ⟨hinj, hsurj⟩, ?_⟩
  intro x i
  exact hq x i

end BMSZ.Theory.LeviExtension.Effective
