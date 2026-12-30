import CombUnipotent.LeviExtension.OrbitGradingLinear

/-! # The value at the identity is the original coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment
open scoped TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q) (a : End ℂ V)

/-- The value at the identity is the original coordinate. -/
theorem orbit_grading_point (i : V × V) :
    entry s a i 1 = orbitGradingLinear Q i a := by simp [entry, orbitGradingLinear]

end BMSZ.Theory.LeviExtension.CompactBase
