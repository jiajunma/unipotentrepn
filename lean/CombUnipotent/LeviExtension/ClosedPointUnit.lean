import CombUnipotent.LeviExtension.FibreRationalPoint
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! # An algebra homomorphism into ℂ sends the localized canonical element to a nonzero unit -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (x : A →ₐ[ℂ] Ω) (a : A)

/-- An algebra homomorphism into ℂ sends the localized canonical element to a nonzero unit. -/
theorem closed_point_unit (w : Localization.Away a →ₐ[ℂ] ℂ) : w (algebraMap A (Localization.Away a) a) ≠ 0 := by
  exact ((IsLocalization.Away.algebraMap_isUnit a).map w.toRingHom).ne_zero

end BMSZ.Theory.LeviExtension.Effective
