import CombUnipotent.Orbit.Eigenflag.LocalizationPowers
import CombUnipotent.Orbit.Eigenflag.CompletionChart

/-! # Local coordinates on a principal open at a character -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {K R A B : Type*} [Field K] [CommRing R] [CommRing A] [CommRing B]

variable [Algebra K R] [Algebra K A] [Algebra K B]

variable [Algebra R A] [IsScalarTower K R A]

/-- A field-valued point of the localization has the same
completed local ring as its restriction before localization. -/
theorem completion_of_localization (M : Submonoid R) [IsLocalization M A]
    (y : A →ₐ[K] K) :
    ∃ u : AdicCompletion ((RingHom.ker y.toRingHom).under R) R ≃ₐ[K]
        AdicCompletion (RingHom.ker y.toRingHom) A,
      ∀ a, u (of _ R a) = of _ A (algebraMap R A a) := by
  let f := IsScalarTower.toAlgHom K R A
  let χ := y.comp f
  have hs : Function.Surjective χ.toRingHom := fun k ↦ ⟨algebraMap K R k, χ.commutes k⟩
  let : (RingHom.ker χ.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective χ.toRingHom hs
  refine completion_of_powers f (localization_mod_powers M A
    (RingHom.ker χ.toRingHom) ?_) (IsLocalization.map_under M A _)
  intro s hs
  exact ((IsLocalization.map_units A (⟨s, hs⟩ : M)).map y).ne_zero

/-- The two changes of coordinates together identify the
completions at the given character. Every numerator from the
original algebra has its prescribed value in the new chart. -/
theorem localized_completion_equiv (M : Submonoid R) [IsLocalization M A]
    (y : A →ₐ[K] K) {J : Ideal B} (e : R ≃ₐ[K] B)
    (hi : (RingHom.ker y.toRingHom).under R = J.comap e.toAlgHom.toRingHom) :
    ∃ u : AdicCompletion (RingHom.ker y.toRingHom) A ≃ₐ[K] AdicCompletion J B,
      ∀ a, u (of _ A (algebraMap R A a)) = of J B (e a) := by
  obtain ⟨v,hv⟩ := completion_of_localization M y
  obtain ⟨w,hw⟩ := completion_of_chart e hi
  refine ⟨v.symm.trans w, fun a ↦ ?_⟩
  rw [AlgEquiv.trans_apply, ← hv, v.symm_apply_apply, hw]

end BMSZ.Orbit.Eigenflag
