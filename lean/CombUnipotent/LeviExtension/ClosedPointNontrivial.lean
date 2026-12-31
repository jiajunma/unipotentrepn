import CombUnipotent.LeviExtension.FibreRationalPoint
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! # The lift of x to the localization forces nontriviality -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (x : A →ₐ[ℂ] Ω) (a : A)

/-- The lift of x to the localization forces nontriviality. -/
theorem closed_point_nontrivial (x : A →ₐ[ℂ] Ω) (a : A) (ha : x a ≠ 0) :
    Nontrivial (Localization.Away a) := by
  let f : Localization.Away a →+* Ω :=
    IsLocalization.Away.lift a (g := x.toRingHom)
      (isUnit_iff_ne_zero.mpr ha)
  apply nontrivial_of_ne (0 : Localization.Away a) (1 : Localization.Away a)
  intro h
  have h' := congrArg f h
  rw [RingHom.map_zero, RingHom.map_one] at h'
  exact zero_ne_one h'

end BMSZ.Theory.LeviExtension.Effective
