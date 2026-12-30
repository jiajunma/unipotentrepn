import CombUnipotent.LeviExtension.LaurentShiftedClass
import CombUnipotent.LeviExtension.CovariantTranslateRegular
import CombUnipotent.LeviExtension.LaurentTranslateSingle
import CombUnipotent.LeviExtension.CovariantTranslatePoint
import CombUnipotent.LeviExtension.LaurentSectionEvaluation
import CombUnipotent.LeviExtension.LaurentCovariantCoefficients
import CombUnipotent.LeviExtension.LaurentCovariantStable

/-! # Pointwise translation intertwines the Laurent shift -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule
open LaurentPolynomial

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Pointwise translation intertwines the Laurent shift. -/
theorem laurent_translate_point (hs : ClassicalCover s) (hl : H ≤ levi s E) (D : H → End ℂ N) :
    let F := covariantModule hE hl D;
    let M := covariantModule hE hl (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h));
    ∀ (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
      (hJ : ∀ (i : ℤ) (f : ↥F) (g : G),
        (J.symm (Finsupp.single i f)).val g =
          (laurentCoefficientsComplex (Poly (middle Q E)) N).symm
            (Finsupp.single i (f.val g)))
      (χ : CoverRing.ring s →ₐ[ℂ] Ω) (c z : Ω) (i : ℤ) (f : ↥F),
      (laurentSectionEvaluation (M := ↥M) (F := ↥F) Ω J c)
          ((covariantTranslatePoint hE hs hl
              (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h)) χ)
            (z ⊗ₜ[ℂ] J.symm (Finsupp.single i f))) =
        c ^ i • ((covariantTranslatePoint hE hs hl D χ) (z ⊗ₜ[ℂ] f)) := by
  intro F M J hJ χ c z i f
  have h :=
    laurent_shifted_class (Ω := Ω) (A := CoverRing.ring s)
      (M := ↥M) (F := ↥F) χ
      (covariantTranslate hE hs hl D)
      (covariantTranslate hE hs hl
        (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h)))
      J
      (covariant_translate_regular (s := s) hE hs hl D)
      (laurent_translate_single hE s hs hl D J hJ)
      c z i f
  unfold covariantTranslatePoint
  exact h

end BMSZ.Theory.LeviExtension.CompactBase
