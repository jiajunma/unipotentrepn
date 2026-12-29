import CombUnipotent.Orbit.Eigenflag.ImagePullback

/-! # Finite affine pullback with exact scalar localization -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {k R A B : Type} [Field k] [CommRing R] [CommRing A] [CommRing B]
  {f : R →+* A} {g : B →+* A} {r s : R}

/-- Further localization preserves injectivity. -/
theorem onto_away.bijective (h : onto_away f s) (hi : Function.Injective f) :
    Function.Bijective (Localization.awayMap f s) := by
  refine ⟨Localization.awayMap_injective_iff.mpr ?_,h⟩
  intro a ha
  exact ⟨0,by rw [hi (ha.trans (map_zero f).symm),mul_zero]⟩

variable [Algebra k R] [Algebra k A] {I : Ideal R} {F : R →ₐ[k] A}

/-- Restrict a map of affine algebras to a base principal open. -/
abbrev restrict_open (F : R →ₐ[k] A) (r : R) :
    Localization.Away r →ₐ[k] Localization.Away (F r) :=
  IsLocalization.Away.mapₐ _ _ F r

theorem restrict_open_apply (F : R →ₐ[k] A) (r x : R) :
    restrict_open F r (algebraMap _ _ x) = algebraMap _ _ (F x) :=
  away_numerator F.toRingHom r x

/-- A finite injection before scalar localization and an
isomorphism after scalar localization, both over the same open. -/
theorem finite_restricted_pullback (h : I ≤ RingHom.ker F.toRingHom)
    (he : ∀ x ∈ RingHom.ker F.toRingHom, r*x ∈ I)
    (hf : finite_over F.toRingHom r) (hs : onto_away F.toRingHom (r*s)) :
    let u := restrict_open (image_pullback F h) (Ideal.Quotient.mk I r)
    u.toRingHom.Finite ∧ Function.Injective u ∧
      Function.Bijective (Localization.awayMap u.toRingHom
        (algebraMap _ _ (Ideal.Quotient.mk I s))) :=
  ⟨image_pullback_finite h hf,image_pullback_injective h he,
    (image_pullback_onto h hs).bijective (image_pullback_injective h he)⟩

end BMSZ.Orbit.Eigenflag
