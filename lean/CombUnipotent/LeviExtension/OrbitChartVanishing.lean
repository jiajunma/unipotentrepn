import CombUnipotent.LeviExtension.OrbitChartFixed
import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection

/-! # Vanishing of the inr coordinates forces membership in C.p -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (T : End ℂ V) (ht : T ∈ C.p)
    {α β : Type} (u : orbit_directions C T ≃ₗ[ℂ] (α ⊕ β → ℂ))

/-- Vanishing of the inr coordinates forces membership in C.p. -/
theorem orbit_chart_vanishing
    (hp : ∀ (y : ↥(orbit_directions C T)) (i : α), u (cartan_orbit ht y) (Sum.inl i) = u y (Sum.inl i))
    (hn : ∀ (y : ↥(orbit_directions C T)) (j : β), u (cartan_orbit ht y) (Sum.inr j) = -u y (Sum.inr j))
    (x : ↥(orbit_directions C T))
    (hx : ∀ (j : β), u x (Sum.inr j) = 0) :
    x.val ∈ C.p := by
  have hc : cartan_orbit ht x = x := by
    apply u.injective
    funext s
    cases s with
    | inl i => exact hp x i
    | inr j => simp [hn x j, hx j]
  have hex := (cartan_orbit_fixed_iff ht x).mp hc
  exact ((fixed_directions_iff ht).mpr hex).2

end BMSZ.Theory.LeviExtension.Effective
