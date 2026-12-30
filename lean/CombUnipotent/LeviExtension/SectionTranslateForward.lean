import CombUnipotent.LeviExtension.CovariantTranslateRegular
import CombUnipotent.LeviExtension.GeometricConjugationRegular
import CombUnipotent.LeviExtension.SectionTranslateWitt
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.CovariantTranslatePoint
import CombUnipotent.LeviExtension.GeometricConjugation
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Forward translation follows by specializing SectionTranslateWitt at the identity -/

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

/-- Forward translation follows by specializing SectionTranslateWitt at the identity. -/
theorem section_translate_forward
    (hs : ClassicalCover s) (hl : H ≤ levi s E) (D : H → End ℂ U)
    (φ : Poly (middle Q E) →ₐ[ℂ] S) (c d : S)
    (h : ∀ b : target (wittSymbol hE s φ c) c d,
      ∀ x ∈ covariantModule hE hl D,
        b.val • x ∈ covariantModule hE hl D)
    (χ : CoverRing.ring s →ₐ[ℂ] Ω) (x : Ω ⊗[ℂ] (End ℂ V)) (t : Ω) :
    (sectionFibreRelations (wittSymbol hE s φ c) c d (covariantModule hE hl D) h
      (geometricConjugation s χ x) t).map
        (covariantTranslatePoint hE hs hl D χ) ≤
      sectionFibreRelations (wittSymbol hE s φ c) c d (covariantModule hE hl D) h x t := by
  simpa only [covariantTranslatePoint, geometricConjugation] using
    (section_translate_witt (V := V) (U := U) hE hs hl D φ c d h χ (fun g => g)
      (by
        intro f
        simpa using (covariant_translate_regular (V := V) (U := U) hE hs hl D f))
      (by
        intro y
        simpa using (geometric_conjugation_regular s y))
      x t)

end BMSZ.Theory.LeviExtension.CompactBase
