import Mathlib.RingTheory.Localization.Pi
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Localizing a finite product at a common parameter -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {B ι : Type*} [CommRing B] [Finite ι]

/-- Localizing the product agrees with localizing the individual factors.
Keep the formula on integral elements, including the empty product. -/
theorem away_product {d : ι → B} {t : B} (ht : ∀ i, d i = t) :
    ∃ F : Localization.Away d ≃+* (ι → Localization.Away t),
      ∀ (a : ι → B) i, F (algebraMap _ _ a) i = algebraMap B _ (a i) := by
  let R := fun _ : ι ↦ B
  let S := fun _ : ι ↦ Localization.Away t
  let M := Submonoid.powers d
  have : ∀ i, IsLocalization (M.map (Pi.evalRingHom R i)) (S i) := by
    intro i
    unfold M
    rw [Submonoid.map_powers]
    change IsLocalization (Submonoid.powers (d i)) (Localization.Away t)
    rw [ht]
    infer_instance
  have h := IsLocalization.bijective_lift_piRingHom_algebraMap_comp_piEvalRingHom
    R S (Localization.Away d) M
  refine ⟨RingEquiv.ofBijective _ h,fun a i ↦ ?_⟩
  exact congrFun (IsLocalization.lift_eq (S := Localization.Away d)
    (IsLocalization.isUnit_piRingHom_algebraMap_comp_piEvalRingHom R S M) a) i

end BMSZ.Orbit.Eigenflag
