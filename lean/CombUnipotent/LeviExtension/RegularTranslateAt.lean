import CombUnipotent.LeviExtension.CovariantTranslateAction
import CombUnipotent.LeviExtension.RegularPointPost
import CombUnipotent.LeviExtension.CovariantTranslateRegular
import CombUnipotent.LeviExtension.CovariantEvaluation

/-! # Evaluating the specialized translate at one gives evaluation of the original section at the character -/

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

/-- Evaluating the specialized translate at one gives evaluation of the original section at the character. -/
theorem regular_translate_at (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (D : H → End ℂ U) (χ : CoverRing.ring s →ₐ[ℂ] Ω)
    (a : Ω) (x : covariantModule hE hl D) :
    (covariantEvaluation hE hl D).baseChange Ω
        (covariantTranslatePoint hE hs hl D χ (a ⊗ₜ[ℂ] x)) =
      a • regularPointMap χ U x.val := by
  let F := covariantModule hE hl D
  letI : AddCommGroup ↥F := F.addCommGroup
  letI : Module ℂ ↥F := F.module'
  have hfun : (fun g ↦ (covariantEvaluation hE hl D)
      (covariantTranslate hE hs hl D g x)) = x.val := by
    funext g
    change x.val (g * 1) = x.val g
    rw [mul_one]
  rw [covariant_translate_action, map_smul,
    ← regular_point_post χ (covariantEvaluation hE hl D)
      (covariant_translate_regular hE hs hl D x), hfun]

end BMSZ.Theory.LeviExtension.CompactBase
