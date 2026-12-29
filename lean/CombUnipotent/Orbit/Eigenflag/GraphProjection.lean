import CombUnipotent.Orbit.Eigenflag.GraphPlane

/-! # Graph charts have invertible base projection -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

omit [FiniteDimensional ℂ V] in
/-- The base projection is invertible on the graph. -/
theorem graph_projection (h : quotient_section P r) (w : P →ₗ[ℂ] V ⧸ P) :
    Function.Bijective ((base_projection h).domRestrict (graph_plane h w)) := by
  constructor
  · intro x y e
    change base_projection h x = base_projection h y at e
    apply Subtype.ext
    have hx := (graph_mem h).mp x.prop
    have hy := (graph_mem h).mp y.prop
    exact (base_split h x).symm.trans (by rw [hx,e,← hy,base_split])
  · intro x
    have hx : (1 + graph_lift h w) x ∈ graph_plane h w := ⟨_,x.prop,rfl⟩
    refine ⟨⟨_,hx⟩,?_⟩
    change base_projection h ((1 + graph_lift h w) x) = _
    rw [graph_value,map_add,base_fixed,base_zero,add_zero]

omit [FiniteDimensional ℂ V] in
theorem graph_injective (h : quotient_section P r) :
    Function.Injective (graph_plane h) := by
  intro u v e
  ext x
  have hu : (1 + graph_lift h u) x ∈ graph_plane h u := ⟨_,x.prop,rfl⟩
  have hx := ((graph_mem h).mp hu).symm.trans ((graph_mem h).mp (e ▸ hu))
  rwa [graph_value,map_add,base_fixed,base_zero,add_zero] at hx

omit [FiniteDimensional ℂ V] in
theorem graph_dimension (h : quotient_section P r) (w : P →ₗ[ℂ] V ⧸ P) :
    finrank ℂ (graph_plane h w) = finrank ℂ P :=
  (LinearEquiv.ofBijective _ (graph_projection h w)).finrank_eq

end BMSZ.Orbit.Eigenflag
