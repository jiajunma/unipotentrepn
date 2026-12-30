import CombUnipotent.Orbit.Eigenflag.UniqueBranch
import CombUnipotent.Orbit.Eigenflag.CompletedLine
import CombUnipotent.Orbit.Eigenflag.LocalBranches
import CombUnipotent.Orbit.Eigenflag.SliceKernel

/-! # The completed branch of a straight line away from the scalar divisor -/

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

/-- The formal line factors through the quotient by p. -/
def line_on_branch (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (y : C.g × ℂ)
    (p : Ideal (image_completion T xs k b)) : Prop :=
  ∃ g, line_map T xs k b y g ∧ p ≤ RingHom.ker g.toRingHom

omit [FiniteDimensional ℂ V] in
theorem line_on_branch.cartan {p : Ideal (image_completion T xs k b)}
    {e : image_completion T xs k b ≃ₐ[ℂ] image_completion T xs k b}
    (h : line_on_branch T xs k b y p) (he : cartan_action T xs k b e) :
    line_on_branch T xs k b (cartan_base C y) (p.comap e.toRingEquiv.toRingHom) := by
  obtain ⟨g,hg,hp⟩ := h
  exact ⟨_,hg.cartan he,fun _ hx ↦ hp hx⟩

omit [FiniteDimensional ℂ V] [Finite τ] in
theorem line_map.avoids {g : image_completion T xs k b →ₐ[ℂ] MvPowerSeries Unit ℂ}
    (hg : line_map T xs k b y g) (hy : y.2 = 1) {s : MvPolynomial τ ℂ}
    (hs : ∀ z, aeval (b z) s = z.2) :
    image_class T xs k b s ∉ RingHom.ker g.toRingHom := by
  intro h
  change g _ = 0 at h
  rw [hg.scalar hy hs] at h
  have ha := congrArg (MvPowerSeries.coeff (Finsupp.single () 1)) h
  simp [MvPowerSeries.coeff_X] at ha

/-- Off the central fibre a straight line in the reduced
image selects exactly one completed component. -/
theorem line_branch_unique (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    (hy : ∀ a : ℂ, a • y ∈ incidence_image C T xs k) (hy' : y.2 = 1) :
    ∃! p : minimalPrimes (image_completion T xs k b), line_on_branch T xs k b y p.val := by
  let u := (Module.finBasis ℂ (orbit_directions C T)).equivFun
  obtain ⟨s,hs⟩ := base_scalar_exists b
  have hs' (z) : aeval (b z) s = z.2 := by rw [hs,base_pair_eval]
  obtain ⟨q,W,v,_,_,_,hv⟩ := local_branches b u hp hk h₂ he ht hc hs'
  obtain ⟨n,hn⟩ := hv.bounded
  obtain ⟨g,hg⟩ := completed_line b hy
  have : IsDomain (MvPowerSeries Unit ℂ) := NoZeroDivisors.to_isDomain _
  obtain ⟨p,hp',hu⟩ := unique_branch_off_scalar hn hv.primes
    (RingHom.ker_isPrime g.toRingHom) (hg.avoids hy' hs')
  refine ⟨p,⟨g,hg,hp'⟩,?_⟩
  rintro r ⟨l,hl,hr⟩
  rw [hl.unique hg] at hr
  exact hu r hr

end BMSZ.Orbit.Eigenflag
