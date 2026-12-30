import CombUnipotent.Orbit.Eigenflag.ProjectionKilling
import CombUnipotent.Orbit.Eigenflag.BranchProjection

/-! # Differences of directions on the same formal branch -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {s : ℂ} {k i : ℕ}

open MvPolynomial

variable {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}

open AdicCompletion
variable {y : C.g × ℂ}
variable {z : C.g × ℂ} {r : minimalPrimes (image_completion T xs k b)}

/-- Any two lines on a single completed branch with the same
scalar velocity differ by an infinitesimal orbit direction. -/
theorem same_branch_tangent
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    (hy : line_on_branch T xs k b y r.val) (hz : line_on_branch T xs k b z r.val)
    (hs : y.2 = z.2) :
    y.1.val - z.1.val ∈ orbit_directions C T := by
  by_contra hn
  obtain ⟨q,hq,hz'⟩ := projection_killing (X := y.1 - z.1) ht hn
  have h : orbit_base_projection q y = orbit_base_projection q z :=
    Prod.ext (sub_eq_zero.mp ((map_sub q y.1 z.1).symm.trans hz')) hs
  let u := (Module.finBasis ℂ (orbit_directions C T)).equivFun
  obtain ⟨W,hw⟩ := linear_model_exists b (parameter_coordinates u) (orbit_base_projection q)
  obtain ⟨v,hv⟩ := local_branches_in_coordinates hp hk h₂ he ht hc hq hw
  have hyz := branch_projection_injective hv hw hy hz h
  rw [hyz,sub_self] at hn
  exact hn (Submodule.zero_mem _)

end BMSZ.Orbit.Eigenflag
