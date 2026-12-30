import CombUnipotent.LeviExtension.OrbitGradingValue
import CombUnipotent.LeviExtension.OrbitGradingPoint

/-! # The orbit entry difference is the coordinate difference -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment
open scoped TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q) (a : End ℂ V)

/-- The orbit entry difference is the coordinate difference. -/
theorem orbit_grading_difference (i : V × V) (g : G) : (orbitPointEntry s a i).val g = orbitGradingLinear Q i ((s.rep g).conj a) - orbitGradingLinear Q i a := by
  change entry s a i g - entry s a i 1 = _
  rw [orbit_grading_value, orbit_grading_point]

end BMSZ.Theory.LeviExtension.CompactBase
