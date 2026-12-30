import CombUnipotent.LeviExtension.CovariantTranslatePoint
import CombUnipotent.LeviExtension.RegularOperatorApply

/-! # The specialized change of frame evaluates the entire family of translates -/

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

/-- The specialized change of frame evaluates the entire family of translates. -/
theorem covariant_translate_action (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (D : H → End ℂ U) (χ : CoverRing.ring s →ₐ[ℂ] Ω)
    (a : Ω) (x : covariantModule hE hl D) :
    covariantTranslatePoint hE hs hl D χ (a ⊗ₜ[ℂ] x) =
      a • regularPointMap χ (covariantModule hE hl D)
        (fun g ↦ covariantTranslate hE hs hl D g x) := by
  let F := covariantModule hE hl D
  letI : AddCommGroup ↥F := F.addCommGroup
  letI : Module ℂ ↥F := F.module'
  exact regular_operator_apply (regularPointMap χ ↥F)
    (covariantTranslate hE hs hl D) a x

end BMSZ.Theory.LeviExtension.CompactBase
