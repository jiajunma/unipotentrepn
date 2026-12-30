import CombUnipotent.LeviExtension.CovariantTranslate
import CombUnipotent.LeviExtension.LaurentCovariantCoefficients
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex
import CombUnipotent.LeviExtension.LaurentCovariantStable

/-! # Left translation preserves Laurent single-coordinate functions -/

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

/-- Left translation preserves Laurent single-coordinate functions. -/
theorem laurent_translate_single (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (D : H → End ℂ N) :
    let F := covariantModule hE hl D
    let M := covariantModule hE hl
      (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h))
    ∀ (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
      (hJ : ∀ (i : ℤ) (f : ↥F) (g : G),
        (J.symm (Finsupp.single i f)).val g =
          (laurentCoefficientsComplex (Poly (middle Q E)) N).symm
            (Finsupp.single i (f.val g)))
      (g : G) (i : ℤ) (f : ↥F),
      (covariantTranslate hE hs hl
          (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h)) g)
          (J.symm (Finsupp.single i f)) =
        J.symm (Finsupp.single i ((covariantTranslate hE hs hl D g) f)) := by
  dsimp only
  intro J hJ g i f
  apply Subtype.ext
  funext k
  have hT :
      ((covariantTranslate hE hs hl
          (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h)) g)
          (J.symm (Finsupp.single i f))).val k =
        (J.symm (Finsupp.single i f)).val (g * k) := by
    simp [covariantTranslate]
  have hR :
      ((covariantTranslate hE hs hl D g) f).val k = f.val (g * k) := by
    simp [covariantTranslate]
  rw [hT, hJ i f (g * k),
    hJ i ((covariantTranslate hE hs hl D g) f) k, hR]

end BMSZ.Theory.LeviExtension.CompactBase
