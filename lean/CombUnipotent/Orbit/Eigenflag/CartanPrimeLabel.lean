import CombUnipotent.Orbit.Eigenflag.CartanPencil

/-! # Cartan action on the canonical labels of the completed branches -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T H : Module.End ℂ V} {P Q : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k : ℕ}

variable {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
  {l : central_planes C T xs k ≃ minimalPrimes (image_completion T xs k b)}
  {e : image_completion T xs k b ≃ₐ[ℂ] image_completion T xs k b}
  {π : Equiv.Perm (minimalPrimes (image_completion T xs k b))}
  {U W : central_planes C T xs k}

/-- On the completed image contraction by minus theta with unchanged
scalar sends the prime with label U to the prime labelled by the
Cartan image of its opposite. -/
theorem cartan_prime_comap (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.p)
    (hc : HasColumns T (induce o k xs)) (hl : pencil_labels l)
    (ha : cartan_action T xs k b e) (U : central_planes C T xs k)
    (ho : opposite C T xs k U.val Q) :
    (l U).val.comap e.toRingEquiv.toRingHom =
      (l ⟨Q.map C.L,cartan_flag hp hk h₂ ht hc ho.2.1⟩).val := by
  obtain ⟨H,hh⟩ := parameter_exists U.prop.1
  let U' : central_planes C T xs k := ⟨U.val.map C.L,cartan_flag hp hk h₂ ht hc U.prop⟩
  let q : minimalPrimes (image_completion T xs k b) :=
    ⟨_,comap_minimal (f := e.toRingEquiv.toRingHom) ha.1 (l U).prop⟩
  have hq : line_on_branch T xs k b (-⟨C.theta H,hh.cartan.1⟩,1) q.val :=
    (hl.line U hh).cartan ha
  obtain ⟨W,hw⟩ := l.surjective q
  rw [← hw] at hq
  have hw' := (negative_pencil_label hp hk h₂ he ht.1 hc hl U' W hh.cartan).mp hq
  have heq : W = ⟨Q.map C.L,cartan_flag hp hk h₂ ht hc ho.2.1⟩ :=
    Subtype.ext (opposite_unique hw' (ho.cartan hp hk h₂ ht hc))
  exact congrArg Subtype.val (hw.symm.trans (congrArg l heq))

/-- Under the canonical pencil labelling the action on
minimal primes is the Cartan image of the opposite label. -/
theorem cartan_prime_label (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.p)
    (hc : HasColumns T (induce o k xs))
    (hl : pencil_labels l) (ha : cartan_action T xs k b e)
    (hπ : ∀ r, (π r).val = r.val.comap e.toRingEquiv.toRingHom)
    (hop : opposite C T xs k U.val W.val) :
    π (l U) = l ⟨W.val.map C.L,cartan_flag hp hk h₂ ht hc W.prop⟩ := by
  apply Subtype.ext
  rw [hπ]
  exact cartan_prime_comap hp hk h₂ he ht hc hl ha U hop

theorem fixed_prime_iff (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.p)
    (hc : HasColumns T (induce o k xs))
    (hl : pencil_labels l) (ha : cartan_action T xs k b e)
    (hπ : ∀ r, (π r).val = r.val.comap e.toRingEquiv.toRingHom)
    (U : central_planes C T xs k) :
    π (l U) = l U ↔ fixed_choice C T xs k U.val := by
  constructor
  · intro h
    obtain ⟨Q,hQ⟩ := has_opposite hp hk h₂ he ht.1 hc U.prop
    have ha' := cartan_prime_label (W := ⟨Q,hQ.2.1⟩) hp hk h₂ he ht hc hl ha hπ hQ
    exact ⟨Q,hQ,congrArg Subtype.val (l.injective (ha'.symm.trans h))⟩
  · rintro ⟨Q,hQ,h⟩
    rw [cartan_prime_label (W := ⟨Q,hQ.2.1⟩) hp hk h₂ he ht hc hl ha hπ hQ]
    exact congrArg l (Subtype.ext h)

end BMSZ.Orbit.Eigenflag
