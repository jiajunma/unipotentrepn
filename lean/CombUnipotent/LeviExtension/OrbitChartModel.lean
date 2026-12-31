import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection
import CombUnipotent.Orbit.Eigenflag.ParameterCoordinates

/-! # Specialize the given linear model to the initial coordinates -/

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

/-- Specialize the given linear model to the initial coordinates. -/
theorem orbit_chart_model
    (he : ∀ (y : C.g × ℂ) (i : α), w (p y) i = u (q y.1) (Sum.inl i))
    {ι : Type}
    (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (W : Option (α ⊕ β) → MvPolynomial ι ℂ)
    (hW : linear_model b (parameter_coordinates u) (orbit_base_projection q) W) :
    linear_model b w p (fun i ↦ W (some (Sum.inl i))) := by
  unfold linear_model at hW ⊢
  intro i y
  exact (hW (some (Sum.inl i)) y).trans (he y i).symm

end BMSZ.Theory.LeviExtension.Effective
