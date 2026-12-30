import CombUnipotent.LeviExtension.GeometricTranslation
import CombUnipotent.LeviExtension.GeometricConjugationFamily
import CombUnipotent.LeviExtension.RegularOmegaEquality
import CombUnipotent.LeviExtension.SectionTranslateForward
import CombUnipotent.LeviExtension.SectionTranslateBoth
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.CovariantTranslatePoint
import CombUnipotent.LeviExtension.GeometricConjugation
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Forward and inverse translation give the relation equality -/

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

/-- Forward and inverse translation give the relation equality. -/
theorem section_translate_equiv
    (hs : ClassicalCover s)
    (hl : H ≤ levi s E)
    (D : H → End ℂ U)
    (φ : Poly (middle Q E) →ₐ[ℂ] S)
    (c d : S)
    (h : ∀ b : target (wittSymbol hE s φ c) c d, ∀ z ∈ covariantModule hE hl D,
      b.val • z ∈ covariantModule hE hl D)
    (χ : CoverRing.ring s →ₐ[ℂ] Ω)
    (x : Ω ⊗[ℂ] (End ℂ V))
    (t : Ω) :
    (sectionFibreRelations (wittSymbol hE s φ c) c d (covariantModule hE hl D) h
      (geometricConjugation s χ x) t).map (covariantTranslatePoint hE hs hl D χ) =
      sectionFibreRelations (wittSymbol hE s φ c) c d (covariantModule hE hl D) h x t := by
  obtain ⟨w, hw₁, hw₂, hw₃, hw₄⟩ := geometric_translation hE hs hl D χ
  obtain ⟨r, hr₁, hr₂⟩ := geometric_conjugation_family s χ
  have hinv :
      geometricConjugationInverse s χ (geometricConjugation s χ x) = x := by
    rw [← hr₂, ← hr₁]
    simpa using r.symm_apply_apply x
  have hA :
      (sectionFibreRelations (wittSymbol hE s φ c) c d (covariantModule hE hl D) h
        (geometricConjugation s χ x) t).map w.toLinearMap ≤
        sectionFibreRelations (wittSymbol hE s φ c) c d (covariantModule hE hl D) h x t := by
    rw [hw₁]
    exact section_translate_forward hE hs hl D φ c d h χ x t
  have kB :
      (sectionFibreRelations (wittSymbol hE s φ c) c d (covariantModule hE hl D) h x t).map
        w.symm.toLinearMap ≤
        sectionFibreRelations (wittSymbol hE s φ c) c d (covariantModule hE hl D) h
          (geometricConjugation s χ x) t := by
    rw [hw₂]
    have hb := section_translate_both hE hs hl D φ c d h χ
      (geometricConjugation s χ x) t
    rw [hinv] at hb
    exact hb
  have heq := regular_omega_equality _ _ _ w hA kB
  rw [hw₁] at heq
  exact heq

end BMSZ.Theory.LeviExtension.CompactBase
