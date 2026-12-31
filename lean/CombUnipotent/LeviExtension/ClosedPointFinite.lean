import CombUnipotent.LeviExtension.FibreRationalPoint
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! # Localization away one element remains finite type -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (x : A →ₐ[ℂ] Ω) (a : A)

/-- Localization away one element remains finite type. -/
theorem closed_point_finite [Algebra.FiniteType ℂ A] : Algebra.FiniteType ℂ (Localization.Away a) := by infer_instance

end BMSZ.Theory.LeviExtension.Effective
