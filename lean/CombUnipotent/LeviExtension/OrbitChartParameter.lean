import CombUnipotent.LeviExtension.OrbitChartLift
import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection

/-! # A linear right inverse supplies the required parameterization -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (T : End ℂ V)

/-- A linear right inverse supplies the required parameterization. -/
theorem orbit_chart_parameter (ht : T ∈ C.p) :
    ∃ d : ↥(orbit_directions C T ⊓ C.p) × ℂ →ₗ[ℂ] End ℂ V,
      (∀ y, d y ∈ C.k ∧ ⁅d y,T⁆ = y.1.val) ∧ ∀ z : ℂ, d (0, z) = 0 := by
  let L : C.k →ₗ[ℂ] End ℂ V :=
    (LinearMap.mulRight ℂ T - LinearMap.mulLeft ℂ T).comp C.k.subtype
  have hLbracket : ∀ D : C.k, L D = ⁅D.val, T⁆ := by
    intro D
    rfl
  have hL : ∀ D : C.k, L D ∈ orbit_directions C T ⊓ C.p := by
    intro D
    apply Submodule.mem_inf.mpr
    apply (fixed_directions_iff ht).mpr
    exact ⟨D.val, D.property, hLbracket D⟩
  let q : C.k →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p) := L.codRestrict _ hL
  have hq : Function.Surjective q := by
    intro y
    have hy : y.val ∈ orbit_directions C T ∧ y.val ∈ C.p :=
      Submodule.mem_inf.mp y.property
    obtain ⟨D, hDk, hD⟩ := (fixed_directions_iff ht).mp hy
    refine ⟨⟨D, hDk⟩, ?_⟩
    apply Subtype.ext
    change L (⟨D, hDk⟩ : C.k) = y.val
    exact (hLbracket (⟨D, hDk⟩ : C.k)).trans hD.symm
  obtain ⟨r, hr⟩ := q.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq)
  have hrq : ∀ y₀, q (r y₀) = y₀ := by
    intro y₀
    have h := congrArg (fun f => f y₀) hr
    simpa using h
  let d : (↥(orbit_directions C T ⊓ C.p) × ℂ) →ₗ[ℂ] End ℂ V :=
    C.k.subtype.comp (r.comp
      (LinearMap.fst ℂ (↥(orbit_directions C T ⊓ C.p)) ℂ))
  refine ⟨d, ?_, ?_⟩
  · intro y
    constructor
    · change (r y.1).val ∈ C.k
      exact (r y.1).property
    · change ⁅(r y.1).val, T⁆ = y.1.val
      have hval := congrArg
        (fun x : ↥(orbit_directions C T ⊓ C.p) => x.val) (hrq y.1)
      change L (r y.1) = y.1.val at hval
      rw [← hLbracket (r y.1)]
      exact hval
  · intro z
    change C.k.subtype (r 0) = 0
    simp

end BMSZ.Theory.LeviExtension.Effective
