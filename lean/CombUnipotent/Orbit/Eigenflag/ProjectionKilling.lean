import CombUnipotent.Orbit.Eigenflag.OrbitBaseProjection

/-! # Orbit projections which kill one transverse direction -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {s : ℂ} {k i : ℕ}

open MvPolynomial

variable {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}

omit [FiniteDimensional ℂ V] in
/-- If a matrix direction is transverse to the orbit, the
common retraction can be chosen to kill it. -/
theorem projection_killing (ht : T ∈ C.g) {X : C.g}
    (hx : X.val ∉ orbit_directions C T) :
    ∃ q : C.g →ₗ[ℂ] orbit_directions C T,
      (∀ a : orbit_directions C T, q ⟨a,directions_le ht a.prop⟩ = a) ∧ q X = 0 := by
  obtain ⟨f,hf,hx'⟩ := LinearMap.exists_extend_of_notMem
    (LinearMap.id : orbit_directions C T →ₗ[ℂ] orbit_directions C T) hx 0
  exact ⟨f ∘ₗ C.g.subtype,fun a ↦ DFunLike.congr_fun hf a,hx'⟩

end BMSZ.Orbit.Eigenflag
