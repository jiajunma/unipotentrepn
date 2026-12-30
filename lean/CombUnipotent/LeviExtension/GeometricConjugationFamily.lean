import CombUnipotent.LeviExtension.RegularInverseOperators
import CombUnipotent.LeviExtension.GeometricConjugationRegular
import CombUnipotent.LeviExtension.GeometricConjugationRegularInverse
import CombUnipotent.LeviExtension.GeometricConjugationApply
import CombUnipotent.LeviExtension.GeometricConjugation
import CombUnipotent.LeviExtension.GeometricConjugationInverse
import CombUnipotent.LeviExtension.StableCoefficientOrbit

/-! # The conjugation operators assemble into an inverse family -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open scoped TensorProduct

variable {V G Ω : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]

/-- The conjugation operators assemble into an inverse family. -/
theorem geometric_conjugation_family (χ : CoverRing.ring s →ₐ[ℂ] Ω) :
    ∃ w : (Ω ⊗[ℂ] End ℂ V) ≃ₗ[Ω] (Ω ⊗[ℂ] End ℂ V),
      w.toLinearMap = geometricConjugation s χ ∧
      w.symm.toLinearMap = geometricConjugationInverse s χ := by
  let A := CoverRing.ring s
  let Y := End ℂ V
  let R : G → End ℂ Y := fun g ↦ (s.rep g).conj.toLinearMap
  let U : G → End ℂ Y := fun g ↦ (s.rep g⁻¹).conj.toLinearMap
  have hR : ∀ u : Y, (fun g ↦ R g u) ∈ regular A Y := by
    intro u
    exact geometric_conjugation_regular (s := s) u
  have hU : ∀ u : Y, (fun g ↦ U g u) ∈ regular A Y := by
    intro u
    exact geometric_conjugation_regular_inverse (s := s) u
  have hRU : ∀ g u, R g (U g u) = u := by
    intro g u
    exact geometric_conjugation_apply (s := s) g u
  have hUR : ∀ g u, U g (R g u) = u := by
    intro g u
    have h := hRU (g⁻¹) u
    simpa only [R, U, inv_inv] using h
  obtain ⟨w, hw, hwi⟩ :=
    regular_inverse_operators (A := A) (U := Y) χ R U hR hU hRU hUR
  refine ⟨w, ?_, ?_⟩
  · simpa only [geometricConjugation, R, Y] using hw
  · simpa only [geometricConjugationInverse, U, Y] using hwi

end BMSZ.Theory.LeviExtension.CompactBase
