import CombUnipotent.Orbit.Eigenflag.ScalarOpen

/-! # Finiteness and injectivity over the reduced projected image -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {k R A B : Type} [Field k] [CommRing R] [CommRing A] [CommRing B]
  {f : R →+* A} {g : B →+* A} {r s : R}

variable [Algebra k R] [Algebra k A] {I : Ideal R} {F : R →ₐ[k] A}

/-- Pullback from a closed subvariety containing the projected
points, with the original base coordinates. -/
def image_pullback (F : R →ₐ[k] A) (h : I ≤ RingHom.ker F.toRingHom) :
    (R ⧸ I) →ₐ[k] A :=
  Ideal.Quotient.liftₐ I F fun _ hx ↦ h hx

theorem image_pullback_mk (h : I ≤ RingHom.ker F.toRingHom) (x : R) :
    image_pullback F h (Ideal.Quotient.mk I x) = F x := rfl

theorem image_pullback_finite (h : I ≤ RingHom.ker F.toRingHom)
    (hf : finite_over F.toRingHom r) :
    finite_over (image_pullback F h).toRingHom (Ideal.Quotient.mk I r) := by
  exact finite_over.of_comp (p := Ideal.Quotient.mk I)
    (g := (image_pullback F h).toRingHom) hf

theorem image_pullback_injective (h : I ≤ RingHom.ker F.toRingHom)
    (he : ∀ x ∈ RingHom.ker F.toRingHom, r*x ∈ I) :
    Function.Injective (Localization.awayMap (image_pullback F h).toRingHom
      (Ideal.Quotient.mk I r)) := by
  apply Localization.awayMap_injective_iff.mpr
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  intro hx
  exact ⟨1,by rw [pow_one,← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (he x hx)⟩

theorem image_pullback_onto (h : I ≤ RingHom.ker F.toRingHom)
    (hs : onto_away F.toRingHom (r*s)) :
    onto_away (Localization.awayMap (image_pullback F h).toRingHom (Ideal.Quotient.mk I r))
      (algebraMap _ _ (Ideal.Quotient.mk I s)) := by
  apply onto_away.localize_left
  rw [← map_mul]
  exact onto_away.of_comp (p := Ideal.Quotient.mk I)
    (g := (image_pullback F h).toRingHom) hs

end BMSZ.Orbit.Eigenflag
