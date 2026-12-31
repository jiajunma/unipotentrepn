import CombUnipotent.LeviExtension.OrbitChartPoint
import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection
import CombUnipotent.Orbit.Eigenflag.ParameterCoordinates

/-! # Retraction coordinates give the orbit chart restriction -/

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

/-- Retraction coordinates give the orbit chart restriction. -/
theorem orbit_chart_restriction
    (ht : T ∈ C.p)
    (hq : ∀ (x : orbit_directions C T), q ⟨x, directions_le ht.1 x.prop⟩ = x)
    (hw : ∀ (x : ↥(orbit_directions C T ⊓ C.p)) (i : α), w x i = u (⟨x.val, x.prop.1⟩ : orbit_directions C T) (Sum.inl i))
    (he : ∀ (y : C.g × ℂ) (i : α), w (p y) i = u (q y.1) (Sum.inl i))
    (j : End ℂ V →ₗ[ℂ] ↥C.g)
    (hj : j.comp C.g.subtype = LinearMap.id) :
    ∀ (x : ↥(orbit_directions C T ⊓ C.p)), p (j x.val, 0) = x := by
  intro x
  let g : ↥C.g := ⟨x.val, x.prop.2.1⟩
  let d : orbit_directions C T := ⟨x.val, x.prop.1⟩
  have hg : j x.val = g := by
    have h := LinearMap.congr_fun hj g
    have h' : j (C.g.subtype g) = g := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
    change j x.val = g at h'
    exact h'
  have hgg : (⟨d, directions_le ht.1 d.prop⟩ : ↥C.g) = g := by
    apply Subtype.ext
    rfl
  have hqd : q g = d := by
    have h := hq d
    rw [hgg] at h
    exact h
  have hqj : q (j x.val) = d := by
    rw [hg]
    exact hqd
  apply w.injective
  funext i
  calc
    w (p (j x.val, 0)) i = u (q (j x.val)) (Sum.inl i) :=
      he (j x.val, 0) i
    _ = u d (Sum.inl i) := by rw [hqj]
    _ = w x i := by simpa [d] using (hw x i).symm

end BMSZ.Theory.LeviExtension.Effective
