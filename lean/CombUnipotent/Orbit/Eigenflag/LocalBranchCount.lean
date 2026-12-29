import CombUnipotent.Orbit.Eigenflag.LocalBranches

/-! # The number of minimal primes in the actual completed image -/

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


variable [Finite τ]

/-- The count is now a count of minimal primes of the completed
image, including in the two-flag cases. -/
theorem local_branch_count (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) :
    (minimalPrimes (image_completion T xs k b)).ncard =
      if exceptional o k xs then 2 else 1 := by
  let u := (Module.finBasis ℂ (orbit_directions C T)).equivFun
  obtain ⟨s,hs⟩ := base_scalar_exists b
  have hs' (a) : aeval (b a) s = a.2 := by rw [hs,base_pair_eval]
  obtain ⟨q,W,v,_,_,_,hv⟩ := local_branches b u hp hk h₂ he ht hc hs'
  rw [hv.primes,Set.ncard_range_of_injective hv.distinct]
  exact (Nat.card_coe_set_eq {P | admissible C T xs k P}).trans
    (top_flag_count hp hk h₂ he ht hc)

end BMSZ.Orbit.Eigenflag
