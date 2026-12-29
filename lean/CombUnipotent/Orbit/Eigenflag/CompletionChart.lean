import CombUnipotent.Orbit.Eigenflag.CompleteTarget

/-! # Completion in a second set of coordinates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {K R A B : Type*} [Field K] [CommRing R] [CommRing A] [CommRing B]

variable [Algebra K R] [Algebra K A] [Algebra K B]

/-- A comparison on all powers respects the ground field and
the ordinary completion maps for the specified target ideal. -/
theorem completion_of_powers {I : Ideal R} {J : Ideal A}
    (f : R →ₐ[K] A) (h : agrees_mod_powers I f.toRingHom)
    (hj : I.map f.toRingHom = J) :
    ∃ u : AdicCompletion I R ≃ₐ[K] AdicCompletion J A, ∀ a, u (of I R a) = of J A (f a) := by
  subst J
  obtain ⟨e, he⟩ := h.completion
  have hc (k : K) : e (algebraMap K _ k) = algebraMap K _ k := by
    rw [AdicCompletion.algebraMap_apply, he, AdicCompletion.algebraMap_apply]
    exact congrArg (of _ A) (f.commutes k)
  have hs (k : K) (a : AdicCompletion I R) : e (k • a) = k • e a := by
    rw [Algebra.smul_def, map_mul, hc, Algebra.smul_def]
  exact ⟨{ e with map_smul' := hs }, he⟩

/-- An isomorphism of the ordinary rings induces the required
isomorphism of the completed algebras at matching ideals. -/
theorem completion_of_chart {I : Ideal R} {J : Ideal B} (e : R ≃ₐ[K] B)
    (hi : I = J.comap e.toAlgHom.toRingHom) :
    ∃ u : AdicCompletion I R ≃ₐ[K] AdicCompletion J B, ∀ a, u (of I R a) = of J B (e a) := by
  refine completion_of_powers e.toAlgHom ⟨?_, ?_⟩ ?_
  · intro n a ha
    rw [← Ideal.map_pow] at ha
    have hx : a ∈ (Ideal.map e.toAlgHom.toRingHom (I ^ n)).comap e.toAlgHom.toRingHom := ha
    rwa [Ideal.comap_map_of_bijective _ e.bijective] at hx
  · exact fun _ ↦ Ideal.Quotient.mk_surjective.comp e.surjective
  · rw [hi, Ideal.map_comap_of_surjective _ e.surjective]

end BMSZ.Orbit.Eigenflag
