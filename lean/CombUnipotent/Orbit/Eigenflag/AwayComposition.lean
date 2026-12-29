import CombUnipotent.Orbit.Eigenflag.FiniteSlice
import CombUnipotent.Orbit.Eigenflag.CoordinateDenominators

/-! # Factorization and finiteness on principal opens -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {k R A B : Type} [Field k] [CommRing R] [CommRing A] [CommRing B]
  {f : R →+* A} {g : B →+* A} {r s : R}

/-- Pullback on a principal open preserves all ordinary numerators. -/
theorem away_numerator (f : R →+* A) (r x : R) :
    Localization.awayMap f r (algebraMap R _ x) =
      algebraMap A _ (f x) := by
  exact IsLocalization.map_eq _ x

theorem away_comp (p : R →+* B) (g : B →+* A) (r : R) :
    (Localization.awayMap g (p r)).comp (Localization.awayMap p r) =
      Localization.awayMap (g.comp p) r := by
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  ext x
  rw [RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,
    away_numerator,away_numerator,away_numerator]
  rfl

theorem finite_over.of_comp {p : R →+* B} (h : finite_over (g.comp p) r) :
    finite_over g (p r) := by
  apply RingHom.Finite.of_comp_finite (f := Localization.awayMap p r)
  rw [away_comp]
  exact h

theorem onto_away.of_comp {p : R →+* B} (h : onto_away (g.comp p) r) :
    onto_away g (p r) := by
  have hs : Function.Surjective
      ((Localization.awayMap g (p r)).comp (Localization.awayMap p r)) := by
    rw [away_comp]
    exact h
  intro y
  obtain ⟨u,hu⟩ := hs y
  exact ⟨_,hu⟩

end BMSZ.Orbit.Eigenflag
