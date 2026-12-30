import CombUnipotent.Orbit.Eigenflag.CartanPrimeLabel
import CombUnipotent.Orbit.Eigenflag.StableLimit

/-! # The fixed minimal primes are counted by stable central planes -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {k j : ℕ} {Q : Submodule ℂ V}
  {H F : Module.End ℂ V} {x y : V}

variable {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
  {p q : minimalPrimes (image_completion T xs k b)}

variable {f : central_planes C T xs k → minimalPrimes (image_completion T xs k b)}

variable {l : central_planes C T xs k ≃ minimalPrimes (image_completion T xs k b)}

variable {e : image_completion T xs k b ≃ₐ[ℂ] image_completion T xs k b}
  {π : Equiv.Perm (minimalPrimes (image_completion T xs k b))}
  {U W : central_planes C T xs k}

/-- Count fixed minimal primes via the stable limit of the
positive eigenspaces on the transformed pencil. -/
theorem fixed_prime_stable (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.p)
    (hc : HasColumns T (induce o k xs))
    (ha : cartan_action T xs k b e)
    (hπ : ∀ r, (π r).val = r.val.comap e.toRingEquiv.toRingHom) :
    {r | π r = r}.ncard = {P | stable_limit C T xs k P}.ncard := by
  obtain ⟨l,hl,_⟩ := pencil_labelling b hp hk h₂ he ht.1 hc
  have hs (U : central_planes C T xs k) :
      π (l U) = l U ↔ stable_limit C T xs k U.val := by
    rw [fixed_prime_iff hp hk h₂ he ht hc hl ha hπ,stable_limit_iff hp hk h₂ he ht.1 hc]
  apply Set.ncard_congr (fun r _ ↦ (l.symm r).val)
  · intro r hr
    apply (hs _).mp
    rw [l.apply_symm_apply]
    exact hr
  · exact fun _ _ _ _ h ↦ l.symm.injective (Subtype.ext h)
  · intro P hP
    let U : central_planes C T xs k := ⟨P,hP.1⟩
    exact ⟨l U,(hs U).mpr hP,congrArg Subtype.val (l.symm_apply_apply U)⟩

/-- The label and count comparison apply to the involution
constructed on this completed image for every choice of coordinates. -/
theorem fixed_prime_realization (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.p)
    (hc : HasColumns T (induce o k xs)) :
    ∃ (l : central_planes C T xs k ≃ minimalPrimes (image_completion T xs k b))
      (e : image_completion T xs k b ≃ₐ[ℂ] image_completion T xs k b)
      (π : Equiv.Perm (minimalPrimes (image_completion T xs k b))),
      pencil_labels l ∧ cartan_action T xs k b e ∧ Function.Involutive π ∧
      (∀ r, (π r).val = r.val.comap e.toRingEquiv.toRingHom) ∧
      (∀ U W : central_planes C T xs k, opposite C T xs k U.val W.val →
        π (l U) = l ⟨W.val.map C.L,cartan_flag hp hk h₂ ht hc W.prop⟩) ∧
      {r | π r = r}.ncard = {P | stable_limit C T xs k P}.ncard := by
  obtain ⟨l,hl,_⟩ := pencil_labelling b hp hk h₂ he ht.1 hc
  obtain ⟨e,ha,π,hπ,hc'⟩ := completed_cartan xs k b ht
  exact ⟨l,e,π,hl,ha,hπ,hc',fun _ _ ↦ cartan_prime_label hp hk h₂ he ht hc hl ha hc',
    fixed_prime_stable hp hk h₂ he ht hc ha hc'⟩

end BMSZ.Orbit.Eigenflag
