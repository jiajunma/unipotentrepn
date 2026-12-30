import CombUnipotent.LeviExtension.RegularTranslateAt
import CombUnipotent.LeviExtension.CovariantPointValue

/-! # Evaluation after translation agrees on the entire extended module with specialization at the character -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Evaluation after translation agrees on the entire extended module with specialization at the character. -/
theorem regular_translate_intertwining (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (D : H → End ℂ U) (χ : CoverRing.ring s →ₐ[ℂ] Ω) :
    (LinearMap.baseChange Ω (covariantEvaluation hE hl D)).comp
      (covariantTranslatePoint hE hs hl D χ) = geometricPointEvaluation hE hl D χ := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  rw [LinearMap.comp_apply, regular_translate_at hE hs hl D χ,
    covariant_point_value hE hl D χ]

end BMSZ.Theory.LeviExtension.CompactBase
