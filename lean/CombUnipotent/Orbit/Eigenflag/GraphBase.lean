import CombUnipotent.Orbit.Eigenflag.IncidenceVelocity

/-! # Splittings for an affine chart of planes -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

/-- A section of the quotient fixes a splitting and therefore
a graph chart on the Grassmannian. -/
def quotient_section (P : Submodule ℂ V) (r : (V ⧸ P) →ₗ[ℂ] V) : Prop :=
  ∀ x, P.mkQ (r x) = x

omit [FiniteDimensional ℂ V] in
theorem section_exists (P : Submodule ℂ V) : ∃ r, quotient_section P r := by
  obtain ⟨r,h⟩ := P.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    P.mkQ_surjective)
  exact ⟨r,fun x ↦ DFunLike.congr_fun h x⟩

/-- Projection along the chosen section. -/
def base_projection (h : quotient_section P r) : V →ₗ[ℂ] P :=
  (LinearMap.id - r ∘ₗ P.mkQ).codRestrict P fun x ↦ by
    rw [← Submodule.Quotient.mk_eq_zero]
    change P.mkQ (x - r (P.mkQ x)) = 0
    rw [map_sub,h,sub_self]

omit [FiniteDimensional ℂ V] in
theorem base_fixed (h : quotient_section P r) (x : P) :
    base_projection h x = x := by
  apply Subtype.ext
  change (x : V) - r (P.mkQ x) = x
  rw [show P.mkQ x = 0 by rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; exact x.prop,map_zero,sub_zero]

omit [FiniteDimensional ℂ V] in
theorem base_zero (h : quotient_section P r) (x : V ⧸ P) :
    base_projection h (r x) = 0 := by
  apply Subtype.ext
  change r x - r (P.mkQ (r x)) = 0
  rw [h,sub_self]

omit [FiniteDimensional ℂ V] in
theorem base_split (h : quotient_section P r) (x : V) :
    (base_projection h x : V) + r (P.mkQ x) = x := sub_add_cancel _ _

end BMSZ.Orbit.Eigenflag
