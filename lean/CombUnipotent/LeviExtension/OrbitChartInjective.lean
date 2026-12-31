import CombUnipotent.LeviExtension.OrbitChartZero
import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection

/-! # The orbit chart is injective -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (T : End ℂ V) (ht : T ∈ C.p)
    {α β : Type} (u : orbit_directions C T ≃ₗ[ℂ] (α ⊕ β → ℂ))

/-- The orbit chart is injective. -/
theorem orbit_chart_injective
    (hn : ∀ (x : ↥(orbit_directions C T)) (j : β),
      u (cartan_orbit ht x) (Sum.inr j) = -u x (Sum.inr j))
    (q : ↥(orbit_directions C T ⊓ C.p) →ₗ[ℂ] (α → ℂ))
    (hq : ∀ (x : ↥(orbit_directions C T ⊓ C.p)) (i : α),
      q x i = u (⟨x.val, x.prop.1⟩ : orbit_directions C T) (Sum.inl i)) :
    Function.Injective q := by
  have hvan : ∀ (x : ↥(orbit_directions C T ⊓ C.p)) (j : β),
      u (⟨x.val, x.prop.1⟩ : orbit_directions C T) (Sum.inr j) = (0 : ℂ) := by
    intro x j
    exact orbit_chart_zero C T ht u hn ⟨x.val, x.prop.1⟩ x.prop.2 j
  intro x y hxy
  apply Subtype.ext
  have hsub : (⟨x.val, x.prop.1⟩ : orbit_directions C T) =
      ⟨y.val, y.prop.1⟩ := by
    apply u.injective
    funext k
    cases k with
    | inl i =>
        exact (hq x i).symm.trans ((congrFun hxy i).trans (hq y i))
    | inr j =>
        exact (hvan x j).trans (hvan y j).symm
  exact congrArg (fun z : orbit_directions C T => z.val) hsub

end BMSZ.Theory.LeviExtension.Effective
