import CombUnipotent.Orbit.Eigenflag.PositiveBranches

/-! # Integral bounds and the punctured positive comparison -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries

variable {A ι : Type*} [CommRing A] [Algebra ℂ A]
  {α β : Type} [Finite α] [Finite β]
  {v : A →ₐ[ℂ] (ι → MvPowerSeries (Option (α ⊕ β)) ℂ)}
  {w : Option (α ⊕ β) → A} {s : A}
  {e : A →ₐ[ℂ] A} {π : Equiv.Perm (minimalPrimes A)}

/-- Keep integral control as well as the localized isomorphism. The
comparison matrix on the original ring is evaluation at the actual
fixed primes, followed by positive restriction. -/
theorem positive_comparison [Finite ι] (hv : GraphFamily v w s)
    (hp : ∀ p, (π p).val = p.val.comap e.toRingHom)
    (hs : w none = s) (he : e s = s)
    (hP : ∀ i, e (w (some (.inl i))) = w (some (.inl i)))
    (hN : ∀ i, e (w (some (.inr i))) = -w (some (.inr i))) :
    ∃ (L : minimalPrimes A ≃ ι) (n : ℕ),
      (∀ p, graph_kernel v.toRingHom (L p) = p.val) ∧
      power_bound (positive_branches v L π).toRingHom s n ∧
      difference_ideal e.toRingHom ≤ RingHom.ker (positive_branches v L π).toRingHom ∧
      (∀ x, positive_branches v L π x = 0 → s ^ (n+n) * x ∈ difference_ideal e.toRingHom) ∧
      ∃ F : Localization.Away (Ideal.Quotient.mk (difference_ideal e.toRingHom) s) ≃+*
          ({p // π p = p} → Localization.Away (X none : MvPowerSeries (Option α) ℂ)),
        ∀ a (p : {p // π p = p}),
          F (algebraMap _ _ (Ideal.Quotient.mk (difference_ideal e.toRingHom) a)) p =
            algebraMap (MvPowerSeries (Option α) ℂ) _ (positive_branches v L π a p) := by
  obtain ⟨L,f,hk,hf,hi,⟨n,hb⟩,ha,_⟩ := signed_graph_action hv hp hs he hP hN
  have : Finite (minimalPrimes A) := Finite.of_equiv ι L.symm
  let r := (positive_restriction α β).toRingHom
  have hr : Function.Surjective r := (positive_restriction_section α β).surjective
  have ht (p) : r (f s p) = X none := by
    change positive_restriction α β (f s p) = _
    rw [hf,← hs,hv.coordinates,positive_restriction_X]
  obtain ⟨g,hg,hc,hz⟩ := fixed_comparison (e := e.toRingHom) hi hb he ha
    (fixed_evaluation_surjective π hr) (fixed_evaluation_kernel π (signed_series_kernel α β))
  let q := Ideal.Quotient.mk (difference_ideal e.toRingHom)
  have hq (a) : g (q a) = positive_branches v L π a := by
    rw [show g (q a) = _ from hg a]
    funext p
    rw [fixed_evaluation_apply,hf]
    rfl
  refine ⟨L,n,hk,?_,?_,?_,?_⟩
  · intro y
    obtain ⟨x,hx⟩ := hc y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    change g (q a) = g (q s) ^ n * y at hx
    rw [hq,hq] at hx
    exact ⟨a,hx⟩
  · intro x hx
    change positive_branches v L π x = 0
    rw [← hq,show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (s ^ (n+n) * x) = 0
    rw [map_mul,map_pow]
    exact hz _ ((hq x).trans hx)
  · obtain ⟨F,hF⟩ := fixed_product_away (e := e.toRingHom) hi hb he ha hr
      (signed_series_kernel α β) ht
    refine ⟨F,fun a p ↦ ?_⟩
    rw [hF,hf]
    rfl

end BMSZ.Orbit.Eigenflag
