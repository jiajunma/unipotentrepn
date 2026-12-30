import CombUnipotent.LeviExtension.OrbitGradingLinear

/-! # The linear coordinate of a conjugate is its pulled back orbit entry -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment
open scoped TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q) (a : End ℂ V)

/-- The linear coordinate of a conjugate is its pulled back orbit entry. -/
theorem orbit_grading_value (i : V × V) (g : G) :
    orbitGradingLinear Q i ((s.rep g).conj a) = entry s a i g := by
  exact (entry_conj s a i g).symm

end BMSZ.Theory.LeviExtension.CompactBase
