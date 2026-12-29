import CombUnipotent.Orbit.Eigenflag.CayleyVariation

/-! # Normalization of a moving plane by its base block -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {D A H L : Module.End ℂ V} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {σ : Type*} {e : E ≃ₗ[ℂ] (σ → ℂ)} {a : σ → TrivSqZeroExt ℂ ℂ}

/-- The base block of a frame A on the plane. -/
def plane_block (h : quotient_section P r) (A : Module.End ℂ V) : Module.End ℂ P :=
  base_projection h ∘ₗ A ∘ₗ P.subtype

/-- Normalizing the frame on the right expresses its plane
in the fixed chart. -/
def plane_coordinate (h : quotient_section P r) (A : Module.End ℂ V) : P →ₗ[ℂ] V ⧸ P :=
  P.mkQ ∘ₗ (A ∘ₗ P.subtype) ∘ₗ Ring.inverse (plane_block h A)

omit [FiniteDimensional ℂ V] in
theorem plane_block_one (h : quotient_section P r) :
    plane_block h 1 = 1 := LinearMap.ext (base_fixed h)

omit [FiniteDimensional ℂ V] in
theorem plane_coordinate_one (h : quotient_section P r) : plane_coordinate h 1 = 0 := by
  rw [plane_coordinate,plane_block_one,Ring.inverse_one]
  ext x
  exact (Submodule.Quotient.mk_eq_zero P).mpr x.prop

omit [FiniteDimensional ℂ V] in
theorem plane_coordinate_spec (h : quotient_section P r) (hu : IsUnit (plane_block h A)) :
    P.map A = graph_plane h (plane_coordinate h A) := by
  have he := graph_of_frame h (A ∘ₗ P.subtype) (unit_equiv hu) (fun _ ↦ rfl)
  rw [range_comp,Submodule.range_subtype] at he
  exact he

theorem regular_vector.comp {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    {M : E → W →ₗ[ℂ] U} {N : E → V →ₗ[ℂ] W}
    (h : regular_vector e M) (k : regular_vector e N) :
    regular_vector e (fun y ↦ M y ∘ₗ N y) := by
  obtain ⟨_,hm⟩ := h.evaluate (local_point.zero σ) (fun _ ↦ rfl)
  obtain ⟨_,hn⟩ := k.evaluate (local_point.zero σ) (fun _ ↦ rfl)
  exact (hm.comp hn).regular

end BMSZ.Orbit.Eigenflag
