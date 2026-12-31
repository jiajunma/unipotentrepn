import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection
import CombUnipotent.Orbit.Eigenflag.ParameterCoordinates

/-! # The map p vanishes on inputs with zero first component -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (T : End ℂ V)
    {α β : Type} (u : orbit_directions C T ≃ₗ[ℂ] (α ⊕ β → ℂ))
    (q : C.g →ₗ[ℂ] orbit_directions C T)
    (w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (α → ℂ))
    (p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p))

/-- The map p vanishes on inputs with zero first component. -/
theorem orbit_chart_time_value
    (he : ∀ y : C.g × ℂ, ∀ i : α, w (p y) i = u (q y.1) (Sum.inl i)) :
    ∀ z : ℂ, p (0, z) = 0 := by
  intro z
  apply w.injective
  funext i
  rw [he (0, z) i]
  simp

end BMSZ.Theory.LeviExtension.Effective
