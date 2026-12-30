import CombUnipotent.LeviExtension.GeometricTranslateRead
import CombUnipotent.LeviExtension.SectionCoefficientTranslate
import CombUnipotent.LeviExtension.SectionCoefficientAction
import CombUnipotent.LeviExtension.CovariantTranslate
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Witt section coefficients translate with the geometric index -/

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

/-- Witt section coefficients translate with the geometric index. -/
theorem section_translate_witt_entry
    (hs : ClassicalCover s) (hl : H ≤ levi s E) (D : H → End ℂ U)
    (φ : Poly (middle Q E) →ₐ[ℂ] S) (c d : S)
    (h : ∀ b : target (wittSymbol hE s φ c) c d,
      ∀ x ∈ covariantModule hE hl D,
        b.val • x ∈ covariantModule hE hl D)
    (g : G) (l : Coordinate V)
    (m : Ω ⊗[ℂ] ↥(covariantModule hE hl D)) :
    (covariantTranslate hE hs hl D g).baseChange Ω
        ((sectionCoefficientAction (wittSymbol hE s φ c) c d
          (covariantModule hE hl D) h (some l)).baseChange Ω m) =
      (sectionCoefficientAction (wittSymbol hE s φ c) c d
          (covariantModule hE hl D) h
          (some (l.comp ((s.rep g).conj.toLinearMap)))).baseChange Ω
        ((covariantTranslate hE hs hl D g).baseChange Ω m) := by
  refine section_coefficient_translate hE hs hl D (wittSymbol hE s φ c) c d h g l
    (l.comp ((s.rep g).conj.toLinearMap)) ?_ m
  intro k
  exact geometric_translate_read hE s φ c g k l

end BMSZ.Theory.LeviExtension.CompactBase
