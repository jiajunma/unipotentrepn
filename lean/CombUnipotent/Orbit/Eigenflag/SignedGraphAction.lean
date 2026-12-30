import CombUnipotent.Orbit.Eigenflag.GraphPrimeAction
import CombUnipotent.Orbit.Eigenflag.SignedQuotient

/-! # The signed substitution on a formal family indexed by its primes -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries

variable {A ι : Type*} [CommRing A] [Algebra ℂ A]
  {α β : Type} [Finite α] [Finite β]
  {v : A →ₐ[ℂ] (ι → MvPowerSeries (Option (α ⊕ β)) ℂ)}
  {w : Option (α ⊕ β) → A} {s : A}
  {e : A →ₐ[ℂ] A} {π : Equiv.Perm (minimalPrimes A)}

/-- Determine both the factor action and the substitution on the common
section from the three blocks of linear coordinates. -/
theorem signed_graph_action (hv : GraphFamily v w s)
    (hp : ∀ p, (π p).val = p.val.comap e.toRingHom)
    (hs : w none = s) (he : e s = s)
    (hP : ∀ i, e (w (some (.inl i))) = w (some (.inl i)))
    (hN : ∀ i, e (w (some (.inr i))) = -w (some (.inr i))) :
    ∃ (L : minimalPrimes A ≃ ι)
      (f : A →+* (minimalPrimes A → MvPowerSeries (Option (α ⊕ β)) ℂ)),
      (∀ p, graph_kernel v.toRingHom (L p) = p.val) ∧
      (∀ a p, f a p = v a (L p)) ∧ Function.Injective f ∧ (∃ n, power_bound f s n) ∧
      (∀ a, f (e a) = product_action π (signed_series α β).toRingHom (f a)) ∧
      ∀ g : MvPowerSeries (Option (α ⊕ β)) ℂ →ₐ[ℂ] A,
        common_section v.toRingHom g.toRingHom →
        ∀ z, e (g z) = g (signed_series α β z) := by
  have hw (k i) : v (e (w k)) i = signed_series α β (X k) := by
    rw [signed_series_X]
    rcases k with _ | (j | j)
    · rw [hs,he,← hs,hv.coordinates]
    · rw [hP,hv.coordinates]
    · rw [hN,map_neg,Pi.neg_apply,hv.coordinates]
  obtain ⟨L,f,hk,hf,hi,hb,ha,hg⟩ := graph_prime_action hv hp hw
  exact ⟨L,f,hk,hf,hi,hb,fun a ↦ funext (ha a),hg⟩

end BMSZ.Orbit.Eigenflag
