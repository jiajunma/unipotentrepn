import CombUnipotent.LeviExtension.RegularInverseOperators
import CombUnipotent.LeviExtension.CovariantTranslatePoint
import CombUnipotent.LeviExtension.RegularTranslateRegularInverse
import CombUnipotent.LeviExtension.RegularTranslateOpposite

/-! # The specialization of translation by a frame is invertible with inverse given by the opposite family -/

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

/-- The specialization of translation by a frame is invertible with inverse given by the opposite family. -/
theorem covariant_translate_iso (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (D : H → End ℂ U) (χ : CoverRing.ring s →ₐ[ℂ] Ω) :
    ∃ w : (Ω ⊗[ℂ] (covariantModule hE hl D)) ≃ₗ[Ω] (Ω ⊗[ℂ] (covariantModule hE hl D)),
      w.toLinearMap = covariantTranslatePoint hE hs hl D χ ∧
      w.symm.toLinearMap =
        regularOperator (Ω := Ω) (G := G) (U := ↥(covariantModule hE hl D))
          (W := ↥(covariantModule hE hl D)) (regularPointMap χ (covariantModule hE hl D))
          (fun g ↦ covariantTranslate hE hs hl D g⁻¹) := by
  let F := covariantModule hE hl D
  let : AddCommGroup ↥F := F.addCommGroup
  let : Module ℂ ↥F := F.module'
  exact regular_inverse_operators χ
    (covariantTranslate hE hs hl D)
    (fun g ↦ covariantTranslate hE hs hl D g⁻¹)
    (covariant_translate_regular hE hs hl D)
    (regular_translate_regular_inverse hE hs hl D)
    (regular_translate_inverse hE hs hl D)
    (regular_translate_opposite hE hs hl D)

end BMSZ.Theory.LeviExtension.CompactBase
