import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection
import CombUnipotent.Orbit.Eigenflag.ParameterCoordinates

/-! # The orbit chart map fixes every point of the intersection -/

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

/-- The orbit chart map fixes every point of the intersection. -/
theorem orbit_chart_point (ht : T ∈ C.p)
    (hq : ∀ x : orbit_directions C T, q ⟨x, directions_le ht.1 x.prop⟩ = x)
    (hw : ∀ (x : ↥(orbit_directions C T ⊓ C.p)) (i : α), w x i = u (⟨x.val, x.prop.1⟩ : orbit_directions C T) (Sum.inl i))
    (he : ∀ (y : C.g × ℂ) (i : α), w (p y) i = u (q y.1) (Sum.inl i)) :
    ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x := by
  intro x
  let a : orbit_directions C T := ⟨x.val, x.prop.1⟩
  let b : C.g := ⟨x.val, x.prop.2.1⟩
  have hba : b = (⟨a, directions_le ht.1 a.prop⟩ : C.g) := by
    apply Subtype.ext
    rfl
  have hqb : q b = a := by
    rw [hba]
    exact hq a
  apply w.injective
  funext i
  change w (p (b, 0)) i = w x i
  calc
    w (p (b, 0)) i = u (q b) (Sum.inl i) := by
      simpa using he (b, 0) i
    _ = u a (Sum.inl i) := by rw [hqb]
    _ = w x i := by
      simpa [a] using (hw x i).symm

end BMSZ.Theory.LeviExtension.Effective
