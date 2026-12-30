import CombUnipotent.LeviExtension.SectionCoefficientTranslate
import CombUnipotent.LeviExtension.SectionParameterTranslate
import CombUnipotent.LeviExtension.GeometricTranslateOperator
import CombUnipotent.LeviExtension.SectionTranslateWittParameter
import CombUnipotent.LeviExtension.SectionTranslateWittEntry
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.CovariantTranslate
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Precompose both regular families with τ and apply GeometricTranslateOperator -/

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

/-- Precompose both regular families with τ and apply GeometricTranslateOperator. -/
theorem section_translate_witt
    (hs : ClassicalCover s)
    (hl : H ≤ levi s E)
    (D : H → End ℂ U)
    (φ : Poly (middle Q E) →ₐ[ℂ] S)
    (c d : S)
    (h : ∀ b : target (wittSymbol hE s φ c) c d, ∀ x ∈ covariantModule hE hl D,
      b.val • x ∈ covariantModule hE hl D)
    (χ : CoverRing.ring s →ₐ[ℂ] Ω)
    (τ : G → G)
    (hT : ∀ f : ↥(covariantModule hE hl D),
      (fun g ↦ covariantTranslate hE hs hl D (τ g) f) ∈
        regular (CoverRing.ring s) ↥(covariantModule hE hl D))
    (hR : ∀ y : End ℂ V,
      (fun g ↦ (s.rep (τ g)).conj.toLinearMap y) ∈
        regular (CoverRing.ring s) (End ℂ V))
    (x : Ω ⊗[ℂ] End ℂ V)
    (t : Ω) :
    (sectionFibreRelations (wittSymbol hE s φ c) c d (covariantModule hE hl D) h
      ((regularOperator (Ω := Ω) (G := G) (U := End ℂ V) (W := End ℂ V)
        (regularPointMap χ (End ℂ V))
        (fun g : G ↦ (s.rep (τ g)).conj.toLinearMap)) x) t).map
        (regularOperator (Ω := Ω) (G := G)
          (U := ↥(covariantModule hE hl D)) (W := ↥(covariantModule hE hl D))
          (regularPointMap χ ↥(covariantModule hE hl D))
          (fun g : G ↦ covariantTranslate hE hs hl D (τ g))) ≤
      sectionFibreRelations (wittSymbol hE s φ c) c d (covariantModule hE hl D) h x t := by
  exact geometric_translate_operator (wittSymbol hE s φ c) c d
    (covariantModule hE hl D) h x t χ
    (fun g : G ↦ covariantTranslate hE hs hl D (τ g)) hT
    (fun g : G ↦ (s.rep (τ g)).conj.toLinearMap) hR
    (fun g m ↦ section_translate_witt_parameter hE hs hl D φ c d h (τ g) m)
    (fun g l m ↦ section_translate_witt_entry hE hs hl D φ c d h (τ g) l m)

end BMSZ.Theory.LeviExtension.CompactBase
