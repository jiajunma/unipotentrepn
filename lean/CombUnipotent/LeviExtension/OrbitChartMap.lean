import CombUnipotent.LeviExtension.OrbitChartPositive
import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection

/-! # Restrict the bracket linear map to the stated intersection -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (T : End ℂ V)

/-- Restrict the bracket linear map to the stated intersection. -/
theorem orbit_chart_map (ht : T ∈ C.p) :
    ∃ q : C.k →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p), ∀ D : C.k, (q D).val = ⁅D.val, T⁆ := by
  let U : Submodule ℂ (End ℂ V) := orbit_directions C T ⊓ C.p
  let L : C.k →ₗ[ℂ] End ℂ V :=
    (LinearMap.mulRight ℂ T - LinearMap.mulLeft ℂ T).comp C.k.subtype
  have hmem : ∀ D : C.k, L D ∈ U := by
    intro D
    change L D ∈ orbit_directions C T ⊓ C.p
    rw [Submodule.mem_inf]
    apply (fixed_directions_iff ht).mpr
    exact ⟨D.val, D.property, rfl⟩
  refine ⟨L.codRestrict U hmem, ?_⟩
  intro D
  rfl

end BMSZ.Theory.LeviExtension.Effective
