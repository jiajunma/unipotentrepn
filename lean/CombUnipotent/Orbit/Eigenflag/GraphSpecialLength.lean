import CombUnipotent.Orbit.Eigenflag.GraphProductLength

/-! # Generic length with arbitrary finite geometric labels -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {R D K : Type} [CommRing R] [CommRing D] [Field K] [Algebra K R] [Algebra K D]
  {ι : Type*} [Finite ι] {s : R} {t : D} {n : ℕ} {p : Ideal R}
  {v : R →ₐ[K] (ι → D)}

/-- An arbitrary finite set of geometric labels gives the
length of the full fibre when each projection induces the same
isomorphism on the reduction. -/
theorem graph_special_length [IsDomain D] [p.IsPrime]
    (hi : Function.Injective v) (hb : power_bound v.toRingHom s n)
    (hs : ∀ i, v s i = t) (ht : t ≠ 0)
    (e : (R ⧸ p) ≃ₐ[K] (D ⧸ Ideal.span {t}))
    (he : ∀ a i, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (v a i)) :
    Module.length (Localization.AtPrime p)
      (LocalizedModule p.primeCompl (R ⧸ Ideal.span {s})) = Nat.card ι := by
  let j := (Finite.equivFin ι).symm
  let w : R →+* (Fin (Nat.card ι) → D) :=
    { toFun := fun a i ↦ v a (j i)
      map_zero' := by ext; simp
      map_one' := by ext; simp
      map_add' := fun x y ↦ by ext; simp
      map_mul' := fun x y ↦ by ext; simp }
  let q := e.symm.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {t}))
  refine graph_product_length (v := w) (q := q) (n := n) ?_ ?_ (fun i ↦ hs (j i)) ht ?_ ?_
  · intro x y h
    apply hi
    funext i
    obtain ⟨k,rfl⟩ := j.surjective i
    exact congrFun h k
  · intro y
    obtain ⟨a,ha⟩ := hb (fun i ↦ y (j.symm i))
    refine ⟨a,funext fun i ↦ ?_⟩
    have h := congrFun ha (j i)
    simp only [Pi.mul_apply,Pi.pow_apply,j.symm_apply_apply] at h
    exact h
  · intro a i
    change e.symm (Ideal.Quotient.mk _ (v a (j i))) = _
    rw [← he,e.symm_apply_apply]
  · intro y
    change e.symm (Ideal.Quotient.mk _ y) = 0 ↔ _
    rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]

end BMSZ.Orbit.Eigenflag
