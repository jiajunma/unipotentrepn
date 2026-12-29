import CombUnipotent.Orbit.Eigenflag.ImagePullback

/-! # Complex characters on principal opens of closed affine sets -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {I : Ideal R} {s : R} {q : R →ₐ[k] k}

/-- Two characters on a principal open agree if all ordinary
numerators have the same value. -/
theorem character_open_ext {x y : Localization.Away s →ₐ[k] k}
    (h : ∀ a : R, x (algebraMap R _ a) = y (algebraMap R _ a)) : x = y := by
  have he : x.toRingHom = y.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext h)
  exact AlgHom.ext fun a ↦ DFunLike.congr_fun he a

theorem character_quotient_open_ext
    {x y : Localization.Away (Ideal.Quotient.mk I s) →ₐ[k] k}
    (h : ∀ a : R, x (algebraMap (R ⧸ I) _ (Ideal.Quotient.mk I a)) =
      y (algebraMap (R ⧸ I) _ (Ideal.Quotient.mk I a))) : x = y := by
  apply character_open_ext
  intro a
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact h a

/-- Evaluation at a point of the quotient away from the zero
set of the chosen polynomial. -/
def quotient_character (hi : I ≤ RingHom.ker q.toRingHom) (hs : q s ≠ 0) :
    Localization.Away (Ideal.Quotient.mk I s) →ₐ[k] k :=
  IsLocalization.Away.liftAlgHom (f := image_pullback q hi) (Ideal.Quotient.mk I s)
    (isUnit_iff_ne_zero.mpr hs)

theorem quotient_character_apply (hi : I ≤ RingHom.ker q.toRingHom)
    (hs : q s ≠ 0) (a : R) :
    quotient_character hi hs (algebraMap (R ⧸ I) _ (Ideal.Quotient.mk I a)) = q a := by
  unfold quotient_character
  rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
  rfl

end BMSZ.Orbit.Eigenflag
