import CombUnipotent.LeviExtension.OrbitChartVanishing
import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection

/-! # Negative-coordinate vanishing gives preimages in P -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (T : End ℂ V) (ht : T ∈ C.p)
    {α β : Type} (u : orbit_directions C T ≃ₗ[ℂ] (α ⊕ β → ℂ))

/-- Negative-coordinate vanishing gives preimages in P. -/
theorem orbit_chart_recover
    (hp : ∀ (x : ↥(orbit_directions C T)) (i : α),
      u (cartan_orbit ht x) (Sum.inl i) = u x (Sum.inl i))
    (hn : ∀ (x : ↥(orbit_directions C T)) (j : β),
      u (cartan_orbit ht x) (Sum.inr j) = -u x (Sum.inr j))
    (q : ↥(orbit_directions C T ⊓ C.p) →ₗ[ℂ] (α → ℂ))
    (hq : ∀ (x : ↥(orbit_directions C T ⊓ C.p)) (i : α),
      q x i = u (⟨x.val, x.prop.1⟩ : orbit_directions C T) (Sum.inl i)) :
    Function.Surjective q := by
  intro f
  let x₀ : ↥(orbit_directions C T) := u.symm (Sum.elim f (0 : β → ℂ))
  have hux : u x₀ = Sum.elim f (0 : β → ℂ) := by
    simpa only [x₀] using u.apply_symm_apply (Sum.elim f (0 : β → ℂ))
  have hx : ∀ j : β, u x₀ (Sum.inr j) = 0 := by
    intro j
    rw [hux]
    rfl
  have hCp : x₀.val ∈ C.p := orbit_chart_vanishing C T ht u hp hn x₀ hx
  let y : ↥(orbit_directions C T ⊓ C.p) :=
    ⟨x₀.val, ⟨x₀.property, hCp⟩⟩
  have hay : (⟨y.val, y.prop.1⟩ : ↥(orbit_directions C T)) = x₀ := by
    apply Subtype.ext
    rfl
  refine ⟨y, ?_⟩
  funext i
  calc
    q y i = u (⟨y.val, y.prop.1⟩ : ↥(orbit_directions C T)) (Sum.inl i) := hq y i
    _ = u x₀ (Sum.inl i) := by rw [hay]
    _ = (Sum.elim f (0 : β → ℂ)) (Sum.inl i) := by rw [hux]
    _ = f i := rfl

end BMSZ.Theory.LeviExtension.Effective
