import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection

/-! # Fixed points in D are characterized by membership in C.p -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (T : End ℂ V) (ht : T ∈ C.p)
    {α β : Type} (u : orbit_directions C T ≃ₗ[ℂ] (α ⊕ β → ℂ))

/-- Fixed points in D are characterized by membership in C.p. -/
theorem orbit_chart_fixed (x : ↥(orbit_directions C T)) : cartan_orbit ht x = x ↔ x.val ∈ C.p := by
  have hfd : x.val ∈ orbit_directions C T ∧ x.val ∈ C.p ↔
      ∃ A ∈ C.k, x.val = ⁅A, T⁆ := fixed_directions_iff ht
  constructor
  · intro hfix
    have hex := (cartan_orbit_fixed_iff ht x).mp hfix
    exact (hfd.mpr hex).2
  · intro hx
    apply (cartan_orbit_fixed_iff ht x).mpr
    exact hfd.mp ⟨x.prop, hx⟩

end BMSZ.Theory.LeviExtension.Effective
