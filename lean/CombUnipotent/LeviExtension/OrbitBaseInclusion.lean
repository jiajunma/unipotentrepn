import CombUnipotent.LeviExtension.MeanCovarianceTest
import CombUnipotent.LeviExtension.OrbitGradingPoint
import CombUnipotent.LeviExtension.MeanLevi
import CombUnipotent.LeviExtension.BaseInvariant

/-! # Orbit-algebra elements lie in the cover coefficient ring -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]

/-- Orbit-algebra elements lie in the cover coefficient ring. -/
theorem orbit_base_inclusion :
    orbitAlgebra s (grading hE) ≤ CoverRing.ring s := by
  intro f hf
  exact matrix_regular (orbit_regular s (grading hE) hf)

end BMSZ.Theory.LeviExtension.CompactBase
