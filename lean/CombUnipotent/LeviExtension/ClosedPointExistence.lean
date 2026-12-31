import Mathlib.Analysis.Complex.Polynomial.Basic
import CombUnipotent.LeviExtension.ClosedPointNontrivial
import CombUnipotent.LeviExtension.ClosedPointFinite
import CombUnipotent.LeviExtension.ClosedPointUnit
import CombUnipotent.LeviExtension.FibreRationalPoint
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! # Localize away from a and evaluate a complex point on its inverse -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (x : A →ₐ[ℂ] Ω) (a : A)

/-- Localize away from a and evaluate a complex point on its inverse. -/
theorem closed_point_existence [Algebra.FiniteType ℂ A] (ha : x a ≠ 0) :
    ∃ z : A →ₐ[ℂ] ℂ, z a ≠ 0 := by
  letI : Nontrivial (Localization.Away a) := closed_point_nontrivial x a ha
  letI : Algebra.FiniteType ℂ (Localization.Away a) := closed_point_finite (a := a)
  obtain ⟨w⟩ := fibre_rational_point (Ω := ℂ) (B := Localization.Away a)
  refine ⟨w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away a)), ?_⟩
  change w (algebraMap A (Localization.Away a) a) ≠ 0
  exact closed_point_unit (a := a) w

end BMSZ.Theory.LeviExtension.Effective
