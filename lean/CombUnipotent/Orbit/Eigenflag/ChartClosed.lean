import CombUnipotent.Orbit.Eigenflag.PolynomialHull

/-! # Closedness of the entire affine incidence in a plane chart -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {r : (V ⧸ P) →ₗ[ℂ] V} {h : quotient_section P r}
  {σ : Type*} [Finite σ] {e : ChartSpace C P ≃ₗ[ℂ] (σ → ℂ)}

/-- The full point set of the chart, including rank drops, is
cut out by its vanishing ideal. No orbit openness is used. -/
theorem chart_points_closed (ht : T ∈ C.g) (hd : finrank ℂ P = k) {z : ChartSpace C P}
    (hz : in_hull e (chart_points C T xs k h) z) : z ∈ chart_points C T xs k h := by
  have ha : ∀ i, ((0 : σ → TrivSqZeroExt ℂ ℂ) i).fst = 0 := fun _ ↦ rfl
  apply (graph_incidence h ht hd z.1 z.2.1 z.2.2).mpr
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    have hg := (chart_lift e ha h x).bilinear (chart_lift e ha h y) C.B
    exact hg.vanish_at hz
      (fun u hu ↦ ((graph_incidence h ht hd u.1 u.2.1 u.2.2).mp hu).1 x hx y hy)
  · intro x hx
    have hx' := chart_lift e ha h x
    have hm := ((chart_matrix e ha T).apply hx').sub ((chart_scalar e ha).smul hx')
    exact sub_eq_zero.mp (hm.vanish_at hz (fun u hu ↦
      sub_eq_zero.mpr (((graph_incidence h ht hd u.1 u.2.1 u.2.2).mp hu).2.1 x hx)))
  · intro i
    exact (chart_middle (e := e) h T ha i).rank_at hz
      (fun u hu ↦ ((graph_incidence h ht hd u.1 u.2.1 u.2.2).mp hu).2.2 i)

end BMSZ.Orbit.Eigenflag
