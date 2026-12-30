import CombUnipotent.LeviExtension.RegularTranslateRegularInverse
import CombUnipotent.LeviExtension.GeometricConjugationRegularInverse
import CombUnipotent.LeviExtension.SectionTranslateWitt
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.CovariantTranslate
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.GeometricConjugationInverse
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Specialize the Witt translation statement to group inversion -/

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

/-- Specialize the Witt translation statement to group inversion. -/
theorem section_translate_both (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (D : H → End ℂ U) (φ : Poly (middle Q E) →ₐ[ℂ] S) (c d : S)
    (h : ∀ b : target (wittSymbol hE s φ c) c d,
      ∀ x ∈ covariantModule hE hl D,
        b.val • x ∈ covariantModule hE hl D)
    (χ : CoverRing.ring s →ₐ[ℂ] Ω) (x : Ω ⊗[ℂ] End ℂ V) (t : Ω) :
    (sectionFibreRelations (wittSymbol hE s φ c) c d
        (covariantModule hE hl D) h (geometricConjugationInverse s χ x) t).map
        (regularOperator (Ω := Ω) (G := G)
          (U := ↥(covariantModule hE hl D))
          (W := ↥(covariantModule hE hl D))
          (regularPointMap χ ↥(covariantModule hE hl D))
          (fun g : G ↦ covariantTranslate hE hs hl D (g⁻¹))) ≤
      sectionFibreRelations (wittSymbol hE s φ c) c d
        (covariantModule hE hl D) h x t := by
  simpa only [geometricConjugationInverse] using
    (section_translate_witt hE hs hl D φ c d h χ (fun g ↦ g⁻¹)
      (fun f ↦ regular_translate_regular_inverse hE hs hl D f)
      (fun y ↦ geometric_conjugation_regular_inverse s y) x t)

end BMSZ.Theory.LeviExtension.CompactBase
