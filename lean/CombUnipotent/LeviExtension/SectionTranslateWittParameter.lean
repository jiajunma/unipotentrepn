import CombUnipotent.LeviExtension.SectionParameterTranslate
import CombUnipotent.LeviExtension.SectionCoefficientAction
import CombUnipotent.LeviExtension.CovariantTranslate
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # The frame-independent none coefficient commutes with translation for the Witt symbol -/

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

/-- The frame-independent none coefficient commutes with translation for the Witt symbol. -/
theorem section_translate_witt_parameter
    (hs : ClassicalCover s)
    (hl : H ≤ levi s E)
    (D : H → End ℂ U)
    (φ : Poly (middle Q E) →ₐ[ℂ] S)
    (c d : S)
    (h : ∀ b : target (wittSymbol hE s φ c) c d,
      ∀ x ∈ covariantModule hE hl D,
        b.val • x ∈ covariantModule hE hl D)
    (g : G)
    (m : Ω ⊗[ℂ] ↥(covariantModule hE hl D)) :
    (covariantTranslate hE hs hl D g).baseChange Ω
        (((sectionCoefficientAction (wittSymbol hE s φ c) c d
          (covariantModule hE hl D) h none).baseChange Ω) m) =
      ((sectionCoefficientAction (wittSymbol hE s φ c) c d
          (covariantModule hE hl D) h none).baseChange Ω)
        (((covariantTranslate hE hs hl D g).baseChange Ω) m) := by
  exact section_parameter_translate (hE := hE) hs hl D (wittSymbol hE s φ c) c d h g m

end BMSZ.Theory.LeviExtension.CompactBase
