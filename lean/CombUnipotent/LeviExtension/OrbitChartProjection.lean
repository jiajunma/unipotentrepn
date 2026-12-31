import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection

/-! # Restrict u to the intersection and project to the inl coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (T : End ℂ V) (ht : T ∈ C.p)
    {α β : Type} (u : orbit_directions C T ≃ₗ[ℂ] (α ⊕ β → ℂ))

/-- Restrict u to the intersection and project to the inl coordinates. -/
theorem orbit_chart_projection :
    ∃ q : ↥(orbit_directions C T ⊓ C.p) →ₗ[ℂ] (α → ℂ),
      ∀ (x : ↥(orbit_directions C T ⊓ C.p)) (i : α),
        q x i = u (⟨x.val, x.prop.1⟩ : orbit_directions C T) (Sum.inl i) := by
  refine ⟨{
    toFun := fun x i =>
      u (⟨x.val, x.prop.1⟩ : orbit_directions C T) (Sum.inl i)
    map_add' := ?_
    map_smul' := ?_
  }, ?_⟩
  · intro x y
    funext i
    change
      u (⟨(x + y).val, (x + y).prop.1⟩ : orbit_directions C T) (Sum.inl i) =
        u (⟨x.val, x.prop.1⟩ : orbit_directions C T) (Sum.inl i) +
          u (⟨y.val, y.prop.1⟩ : orbit_directions C T) (Sum.inl i)
    have hadd :
        (⟨(x + y).val, (x + y).prop.1⟩ : orbit_directions C T) =
          (⟨x.val, x.prop.1⟩ : orbit_directions C T) +
            (⟨y.val, y.prop.1⟩ : orbit_directions C T) := by
      apply Subtype.ext
      rfl
    rw [hadd]
    rw [map_add]
    rfl
  · intro r x
    funext i
    change
      u (⟨(r • x).val, (r • x).prop.1⟩ : orbit_directions C T) (Sum.inl i) =
        r • u (⟨x.val, x.prop.1⟩ : orbit_directions C T) (Sum.inl i)
    have hsmul :
        (⟨(r • x).val, (r • x).prop.1⟩ : orbit_directions C T) =
          r • (⟨x.val, x.prop.1⟩ : orbit_directions C T) := by
      apply Subtype.ext
      rfl
    rw [hsmul]
    simp only [map_smul, Pi.smul_apply]
  · intro x i
    rfl

end BMSZ.Theory.LeviExtension.Effective
