import CombUnipotent.LeviExtension.SectionCoefficientApply
import CombUnipotent.LeviExtension.CovariantTranslate
import CombUnipotent.LeviExtension.SectionCoefficientAction
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Pointwise coefficient values commute with translation -/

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

/-- Pointwise coefficient values commute with translation. -/
theorem section_translate_entry (hs : ClassicalCover s) (hl : H ≤ levi s E) (D : H → End ℂ U) (u : G → S ⊗[ℂ] End ℂ V) (c d : S) (h : ∀ b : target u c d, ∀ x ∈ covariantModule hE hl D, b.val • x ∈ covariantModule hE hl D) (g : G) (l j : Coordinate V) (he : ∀ k : G, read l (u (g * k)) = read j (u k)) (m : ↥(covariantModule hE hl D)) :
  (covariantTranslate hE hs hl D g) (sectionCoefficientAction u c d (covariantModule hE hl D) h (some l) m) =
    sectionCoefficientAction u c d (covariantModule hE hl D) h (some j) (covariantTranslate hE hs hl D g m) := by
  apply Subtype.ext
  funext k
  have h₁ := congrFun
    (section_coefficient_apply u c d (covariantModule hE hl D) h (some l) m)
    (g * k)
  have h₂ := congrFun
    (section_coefficient_apply u c d (covariantModule hE hl D) h (some j)
      (covariantTranslate hE hs hl D g m)) k
  change (sectionCoefficientAction u c d (covariantModule hE hl D) h (some l) m).val
      (g * k) =
    (sectionCoefficientAction u c d (covariantModule hE hl D) h (some j)
      (covariantTranslate hE hs hl D g m)).val k
  rw [h₁, h₂]
  change read l (u (g * k)) • m.val (g * k) =
    read j (u k) • m.val (g * k)
  rw [he k]

end BMSZ.Theory.LeviExtension.CompactBase
