import CombUnipotent.Orbit.Eigenflag.GraphAgreement

/-! # Indexing a formal family by its actual minimal primes -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {ι σ : Type*} {v : A →ₐ[K] (ι → MvPowerSeries σ K)} {w : σ → A} {s : A}

/-- The kernel of projection identifies the indices with the minimal primes. -/
theorem graph_prime_indices (hv : GraphFamily v w s) :
  ∃ L : ι ≃ minimalPrimes A, ∀ i, (L i).val = graph_kernel v.toRingHom i := by
  let F : ι → minimalPrimes A := fun i ↦
    ⟨graph_kernel v.toRingHom i, by
      rw [hv.primes]
      exact ⟨i, rfl⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro i j hij
      apply hv.distinct
      exact congrArg (fun x : minimalPrimes A ↦ x.val) hij
    · intro r
      have hr : r.val ∈ Set.range (graph_kernel v.toRingHom) := by
        rw [← hv.primes]
        exact r.property
      rcases hr with ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩
  refine ⟨Equiv.ofBijective F hF, ?_⟩
  intro i
  rfl

end BMSZ.Orbit.Eigenflag
