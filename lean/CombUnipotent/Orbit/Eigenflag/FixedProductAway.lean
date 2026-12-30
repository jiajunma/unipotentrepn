import CombUnipotent.Orbit.Eigenflag.FixedComparison
import CombUnipotent.Orbit.Eigenflag.FixedProduct
import CombUnipotent.Orbit.Eigenflag.AwayProduct

/-! # The punctured fixed scheme of an equivariant inclusion in a product -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {A B D ι : Type*} [CommRing A] [CommRing B] [CommRing D] [Finite ι]
  {s : A} {t : D} {n : ℕ} {e : A →+* A} {u : B →+* B} {v : A →+* (ι → B)}
  {r : B →+* D} {π : Equiv.Perm ι}

/-- The localized comparison is the specified evaluation on each stable
factor. It is an equivalence even when the original fixed scheme has
scalar torsion or the permutation has no fixed points. -/
theorem fixed_product_away (hi : Function.Injective v) (hv : power_bound v s n)
    (hs : e s = s) (he : ∀ a, v (e a) = product_action π u (v a))
    (hr : Function.Surjective r) (hk : difference_ideal u = RingHom.ker r)
    (ht : ∀ i, r (v s i) = t) :
    ∃ F : Localization.Away (Ideal.Quotient.mk (difference_ideal e) s) ≃+*
        ({i // π i = i} → Localization.Away t),
      ∀ a (i : {i // π i = i}),
        F (algebraMap _ _ (Ideal.Quotient.mk (difference_ideal e) a)) i = algebraMap D _ (r (v a i.val)) := by
  obtain ⟨g,hg,hb,hk'⟩ := fixed_comparison hi hv hs he
    (fixed_evaluation_surjective π hr) (fixed_evaluation_kernel π hk)
  let q := Ideal.Quotient.mk (difference_ideal e)
  have h (i : {i // π i = i}) : g (q s) i = t := by
    rw [show g (q s) = _ from hg s, fixed_evaluation_apply,ht]
  obtain ⟨E,hE⟩ := away_product h
  let G := RingEquiv.ofBijective _ (power_away_bijective hb hk')
  refine ⟨G.trans E,fun a i ↦ ?_⟩
  have ha : Localization.awayMap g (q s) (algebraMap _ _ (q a)) = algebraMap ({i // π i = i} → D) _ (g (q a)) :=
    IsLocalization.map_eq _ (q a)
  change E (Localization.awayMap g (q s) (algebraMap _ _ (q a))) i = _
  rw [ha,hE,show g (q a) = _ from hg a,fixed_evaluation_apply]

end BMSZ.Orbit.Eigenflag
