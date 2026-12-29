import CombUnipotent.Orbit.Eigenflag.OrbitBaseProjection
import CombUnipotent.Orbit.Eigenflag.BranchGraphEquiv

/-! # The same ambient coordinates on each completed geometric branch -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {L : Fin k → Dual ℂ V} {v : Fin k → V}
  {p : Brackets V k} {Q : Submodule ℂ V}
  {r : (V ⧸ P) →ₗ[ℂ] V} {w : P →ₗ[ℂ] V ⧸ P}


open MvPolynomial

variable {τ σ ι : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}
  {e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ)}
  {y : ChartSpace C P}
  {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}


open AdicCompletion

variable {t : MvPolynomial τ ℂ}

variable {δ : Type}
  {q : C.g →ₗ[ℂ] orbit_directions C T}
  {u : orbit_directions C T ≃ₗ[ℂ] (δ → ℂ)} {W : Option δ → MvPolynomial τ ℂ}

/-- A common set of base polynomials for the orbit directions
and the parameter gives the series coordinates on every branch. -/
theorem completed_branch_model [Finite σ] [Finite τ] [Finite δ]
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (hl : separates_plane P L) (hz : plane_line P (d.symm z)) (hn : d.symm z L = 1)
    {χ : slice_open T xs b d L t →ₐ[ℂ] ℂ}
    (hχ : ∀ f, χ (slice_class T xs b d L t f) = cone_eval (aeval (b 0)) z f)
    (hq : ∀ a : orbit_directions C T, q ⟨a,directions_le ht a.prop⟩ = a)
    (hw : linear_model b (parameter_coordinates u) (orbit_base_projection q) W) :
    ∃ g : AdicCompletion (RingHom.ker χ.toRingHom) (slice_open T xs b d L t) ≃ₐ[ℂ]
        MvPowerSeries (Option δ) ℂ,
      ∀ i, g (of _ _ (open_pullback T xs b d L t (projected_class T xs k b t (W i)))) =
        MvPowerSeries.X i := by
  let e := (Module.finBasis ℂ (ChartSpace C P)).equivFun
  obtain ⟨r,h,hr⟩ := hl.section hz.1
  obtain ⟨a,ha⟩ := branch_graph_equiv ht hP e h hl hr hz hn hχ
  obtain ⟨w,hw'⟩ := linear_model_exists e (parameter_coordinates u) (chart_projection P q)
  obtain ⟨g,hg⟩ := completed_incidence hp hk h₂ he ht hc hP h hq hw'
  refine ⟨a.trans g.symm, fun i ↦ ?_⟩
  rw [AlgEquiv.trans_apply, ha (W i) (w i) (fun y ↦ ?_), ← hg, g.symm_apply_apply]
  rw [hw', hw, orbit_base_projection_chart]

end BMSZ.Orbit.Eigenflag
