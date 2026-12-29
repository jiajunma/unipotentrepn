import CombUnipotent.Orbit.Eigenflag.GraphProjection

/-! # The graph chart and normalization of a frame -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

omit [FiniteDimensional ℂ V] in
/-- Normalize any frame with invertible base projection.
This formula is also valid for a frame that depends on parameters. -/
theorem graph_of_frame (h : quotient_section P r) {U : Type*}
    [AddCommGroup U] [Module ℂ U] (d : U →ₗ[ℂ] V)
    (e : U ≃ₗ[ℂ] P) (he : ∀ x, base_projection h (d x) = e x) :
    range d = graph_plane h (P.mkQ ∘ₗ d ∘ₗ e.symm.toLinearMap) := by
  ext y
  rw [graph_mem]
  constructor
  · rintro ⟨x,rfl⟩
    rw [he,comp_apply,comp_apply,LinearEquiv.coe_toLinearMap,e.symm_apply_apply]
  · intro hy
    let x := e.symm (base_projection h y)
    have hx : base_projection h (d x) = base_projection h y := (he _).trans (e.apply_symm_apply _)
    change P.mkQ y = P.mkQ (d x) at hy
    refine ⟨x,(base_split h (d x)).symm.trans ?_⟩
    rw [hx,← hy,base_split]

omit [FiniteDimensional ℂ V] in
theorem graph_chart (h : quotient_section P r) :
    Function.Bijective ((base_projection h).domRestrict Q) ↔
      ∃! w, Q = graph_plane h w := by
  constructor
  · intro hb
    let e := LinearEquiv.ofBijective _ hb
    have he : ∀ x : Q, base_projection h x = e x := fun _ ↦ rfl
    have hg := graph_of_frame h Q.subtype e he
    rw [Submodule.range_subtype] at hg
    exact ⟨_,hg,fun _ h' ↦ graph_injective h (h'.symm.trans hg)⟩
  · rintro ⟨w,rfl,_⟩
    exact graph_projection h w

end BMSZ.Orbit.Eigenflag
