import CombUnipotent.Orbit.Eigenflag.ChartMinors

/-! # Dual points of the reduced incidence satisfy all tangent equations -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {σ : Type*} [Finite σ] {e : ChartSpace C P ≃ₗ[ℂ] (σ → ℂ)}
  {a : σ → TrivSqZeroExt ℂ ℂ} {h : quotient_section P r}

theorem chart_isotropic (ht : T ∈ C.g) (hd : finrank ℂ P = k)
    (ha : polynomial_velocity (vanishing_set e (chart_points C T xs k h)) a)
    (x : V) (hx : x ∈ P) (y : V) (hy : y ∈ P) :
    C.B (graph_lift h (affine_direction e a).2.2 x) y +
      C.B x (graph_lift h (affine_direction e a).2.2 y) = 0 := by
  have hg := (chart_lift e ha.1 h x).bilinear (chart_lift e ha.1 h y) C.B
  have hv := hg.zero_on ha
    (fun z hz ↦ ((graph_incidence h ht hd z.1 z.2.1 z.2.2).mp hz).1 x hx y hy)
  simpa only [Prod.snd_zero,map_zero,add_zero,one_apply_eq_self] using hv

theorem chart_eigen (ht : T ∈ C.g) (hd : finrank ℂ P = k)
    (ha : polynomial_velocity (vanishing_set e (chart_points C T xs k h)) a)
    (x : V) (hx : x ∈ P) :
    (affine_direction e a).1.val x + T (graph_lift h (affine_direction e a).2.2 x) =
      (affine_direction e a).2.1 • x := by
  have hx' := chart_lift e ha.1 h x
  have hm := ((chart_matrix e ha.1 T).apply hx').sub ((chart_scalar e ha.1).smul hx')
  have hv := hm.zero_on ha
    (fun z hz ↦ sub_eq_zero.mpr (((graph_incidence h ht hd z.1 z.2.1 z.2.2).mp hz).2.1 x hx))
  simpa only [Prod.fst_zero,Prod.snd_zero,Submodule.coe_zero,map_zero,add_zero,
    one_apply_eq_self,zero_smul] using sub_eq_zero.mp hv

/-- Every dual point of the reduced incidence satisfies all
linearized equations, with the actual graph lifts as witnesses. -/
theorem chart_tangent (ht : T ∈ C.g) (hd : finrank ℂ P = k)
    (ha : polynomial_velocity (vanishing_set e (chart_points C T xs k h)) a) :
    tangent_equations C T P xs (affine_direction e a).1.val
      (affine_direction e a).2.1 (affine_direction e a).2.2 :=
  ⟨(affine_direction e a).1.prop,_,_,(graph_velocity h _).symm,
    chart_isotropic ht hd ha,fun x _ y _ ↦ graph_pairing C h _ x y,
    chart_eigen ht hd ha,chart_minors ht hd ha⟩

end BMSZ.Orbit.Eigenflag
