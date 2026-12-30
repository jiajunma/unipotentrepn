import CombUnipotent.LeviExtension.SectionCoefficientApply
import CombUnipotent.LeviExtension.CovariantTranslate
import CombUnipotent.LeviExtension.SectionCoefficientAction
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Translation commutes with the zero-option coefficient action -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G S U Ω : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Translation commutes with the zero-option coefficient action. -/
theorem section_translate_parameter
    (hs : ClassicalCover s) (hl : H ≤ levi s E) (D : H → End ℂ U)
    (u : G → S ⊗[ℂ] End ℂ V) (c d : S)
    (h : ∀ b : target u c d, ∀ x ∈ covariantModule hE hl D,
      b.val • x ∈ covariantModule hE hl D)
    (g : G) (m : ↥(covariantModule hE hl D)) :
    covariantTranslate hE hs hl D g
        (sectionCoefficientAction u c d (covariantModule hE hl D) h none m) =
      sectionCoefficientAction u c d (covariantModule hE hl D) h none
        (covariantTranslate hE hs hl D g m) := by
  let F := covariantModule hE hl D
  let T := covariantTranslate hE hs hl D g
  let C := sectionCoefficientAction u c d F h
  change T (C none m) = C none (T m)
  apply Subtype.ext
  funext k
  change (C none m).val (g * k) = (C none (T m)).val k
  have h1 : (C none m).val =
      (totalCoefficient u c d none).val • m.val := by
    exact section_coefficient_apply u c d F h none m
  have h2 : (C none (T m)).val =
      (totalCoefficient u c d none).val • (T m).val := by
    exact section_coefficient_apply u c d F h none (T m)
  rw [h1, h2]
  change c • m.val (g * k) = c • (T m).val k
  rfl

end BMSZ.Theory.LeviExtension.CompactBase
