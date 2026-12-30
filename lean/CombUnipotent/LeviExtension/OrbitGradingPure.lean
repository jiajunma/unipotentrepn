import CombUnipotent.LeviExtension.OrbitGradingLinear

/-! # The coordinate of the constant unit tensor is its scalar image -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment
open scoped TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q) (a : End ℂ V)

/-- The coordinate of the constant unit tensor is its scalar image. -/
theorem orbit_grading_pure {S : Type} [CommRing S] [Algebra ℂ S] (i : V × V) :
    read (orbitGradingLinear Q i) ((1 : S) ⊗ₜ[ℂ] a) =
      algebraMap ℂ S (orbitGradingLinear Q i a) := by
  rw [read_pure, Algebra.algebraMap_eq_smul_one]

end BMSZ.Theory.LeviExtension.CompactBase
