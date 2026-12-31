import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection
import CombUnipotent.Orbit.Eigenflag.ParameterCoordinates

/-! # Compose the positive-coordinate map with the inverse of w -/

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

/-- Compose the positive-coordinate map with the inverse of w. -/
theorem orbit_chart_representation : ∃ p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p), ∀ y i, w (p y) i = u (q y.1) (Sum.inl i) := by
  let L : C.g × ℂ →ₗ[ℂ] (α → ℂ) :=
    { toFun := fun y i => u (q y.1) (Sum.inl i)
      map_add' := by
        intro y z
        funext i
        simp
      map_smul' := by
        intro c y
        funext i
        simp }
  refine ⟨w.symm.toLinearMap.comp L, ?_⟩
  intro y i
  change w (w.symm (L y)) i = u (q y.1) (Sum.inl i)
  exact congrFun (w.apply_symm_apply (L y)) i

end BMSZ.Theory.LeviExtension.Effective
