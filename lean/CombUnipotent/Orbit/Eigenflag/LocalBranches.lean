import CombUnipotent.Orbit.Eigenflag.ImageGraphInclusion
import CombUnipotent.Orbit.Eigenflag.GraphFamily

/-! # Formal branches of the actual reduced eigenflag image -/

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


variable [Finite τ] [Finite δ]

/-- The graph system for the completed image in any given
coordinates supplied by a common projection. -/
theorem local_branches_in_coordinates
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    (hq : ∀ a : orbit_directions C T, q ⟨a,directions_le ht a.prop⟩ = a)
    (hw : linear_model b (parameter_coordinates u) (orbit_base_projection q) W) :
    ∃ v : image_completion T xs k b →ₐ[ℂ] (central_planes C T xs k → MvPowerSeries (Option δ) ℂ),
      GraphFamily v (fun i ↦ image_class T xs k b (W i)) (image_class T xs k b (W none)) := by
  obtain ⟨v,hi,hb,hx⟩ := image_graph_inclusion hp hk h₂ he ht hc hq hw
  let : Finite (central_planes C T xs k) := (central_planes_nonempty_finite hp hk h₂ he ht hc).2
  let w (i) := Ideal.Quotient.mk (image_equations T xs k b) (W i)
  have hw' (i) : w i ∈ image_origin T xs k b := by
    apply Ideal.mem_map_of_mem
    apply (variables_test _).mpr
    have hz := base_model_zero hw i
    rw [_root_.map_zero] at hz
    exact hz
  exact ⟨v,graph_family (v := v) (w := w) hi none hb hw' hx⟩

/-- The reduced image has one formal graph per central plane.
All branches use a common system of orbit coordinates, and the
last variable is the given polynomial representing the scalar. -/
theorem local_branches (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (u : orbit_directions C T ≃ₗ[ℂ] (δ → ℂ))
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    {s : MvPolynomial τ ℂ} (hs : ∀ a, aeval (b a) s = a.2) :
    ∃ (q : C.g →ₗ[ℂ] orbit_directions C T) (W : Option δ → MvPolynomial τ ℂ)
      (v : image_completion T xs k b →ₐ[ℂ] (central_planes C T xs k → MvPowerSeries (Option δ) ℂ)),
      (∀ a : orbit_directions C T, q ⟨a,directions_le ht a.prop⟩ = a) ∧
      linear_model b (parameter_coordinates u) (orbit_base_projection q) W ∧
      W none = s ∧ GraphFamily v (fun i ↦ image_class T xs k b (W i)) (image_class T xs k b s) := by
  obtain ⟨q,hq⟩ := orbit_base_projection_exists C T ht
  obtain ⟨W,hw⟩ := linear_model_exists b (parameter_coordinates u) (orbit_base_projection q)
  obtain ⟨v,hv⟩ := local_branches_in_coordinates hp hk h₂ he ht hc hq hw
  rw [base_model_scalar hw hs]
  exact ⟨q,W,v,hq,hw,rfl,hv⟩

end BMSZ.Orbit.Eigenflag
