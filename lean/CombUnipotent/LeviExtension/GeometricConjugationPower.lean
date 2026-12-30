import CombUnipotent.LeviExtension.GeometricConjugationLift
import CombUnipotent.LeviExtension.GeometricConjugationOne
import CombUnipotent.LeviExtension.GeometricConjugation
import CombUnipotent.LeviExtension.RegularPost

/-! # Geometric conjugation evaluation preserves products, units, and powers -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]

/-- Geometric conjugation evaluation preserves products, units, and powers. -/
theorem geometric_conjugation_power (χ : CoverRing.ring s →ₐ[ℂ] Ω) (x : Ω ⊗[ℂ] End ℂ V) (n : ℕ) :
    geometricConjugation s χ (x ^ n) = geometricConjugation s χ x ^ n := by
  induction n with
  | zero =>
      simpa only [pow_zero] using geometric_conjugation_one (s := s) χ
  | succ n ih =>
      calc
        geometricConjugation s χ (x ^ (n + 1)) =
            geometricConjugation s χ (x ^ n) * geometricConjugation s χ x := by
          rw [pow_succ, geometric_conjugation_lift]
        _ = geometricConjugation s χ x ^ n * geometricConjugation s χ x := by
          rw [ih]
        _ = geometricConjugation s χ x ^ (n + 1) := by
          rw [pow_succ]

end BMSZ.Theory.LeviExtension.CompactBase
