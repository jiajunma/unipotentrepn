import CombUnipotent.Orbit.Eigenflag.GraphBase

/-! # Nilpotent graph lifts and their plane coordinates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

/-- The off-diagonal map extending the graph coordinate.
This dependence on the coordinate is linear. -/
def graph_lift (h : quotient_section P r) :
    (P →ₗ[ℂ] V ⧸ P) →ₗ[ℂ] Module.End ℂ V where
  toFun w := r ∘ₗ w ∘ₗ base_projection h
  map_add' w v := by ext; simp
  map_smul' a w := by ext; simp

/-- Plane in the graph chart. -/
def graph_plane (h : quotient_section P r) (w : P →ₗ[ℂ] V ⧸ P) : Submodule ℂ V :=
  P.map (1 + graph_lift h w)

omit [FiniteDimensional ℂ V] in
theorem graph_sq (h : quotient_section P r) (w : P →ₗ[ℂ] V ⧸ P) (x : V) :
    graph_lift h w (graph_lift h w x) = 0 := by
  change r (w (base_projection h (r _))) = 0
  rw [base_zero,map_zero,map_zero]

omit [FiniteDimensional ℂ V] in
theorem graph_value (h : quotient_section P r) (w : P →ₗ[ℂ] V ⧸ P) (x : P) :
    (1 + graph_lift h w) x = (x : V) + r (w x) := by
  change (x : V) + r (w (base_projection h x)) = _
  rw [base_fixed]

omit [FiniteDimensional ℂ V] in
theorem graph_velocity (h : quotient_section P r) (w : P →ₗ[ℂ] V ⧸ P) :
    plane_velocity P (graph_lift h w) = w := by
  ext x
  change P.mkQ (r (w (base_projection h x))) = w x
  rw [h,base_fixed]

omit [FiniteDimensional ℂ V] in
theorem graph_mem (h : quotient_section P r) {y : V} :
    y ∈ graph_plane h w ↔ P.mkQ y = w (base_projection h y) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [graph_value h w ⟨x,hx⟩,map_add,h,map_add,base_fixed,base_zero,
      show P.mkQ x = 0 by rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; exact hx,
      zero_add,add_zero]
  · intro e
    refine ⟨_,(base_projection h y).prop,?_⟩
    rw [graph_value,← e,base_split]

end BMSZ.Orbit.Eigenflag
