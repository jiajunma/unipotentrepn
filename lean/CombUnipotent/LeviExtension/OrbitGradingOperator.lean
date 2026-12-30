import CombUnipotent.LeviExtension.OrbitGradingDifference
import CombUnipotent.LeviExtension.OrbitGradingPure

/-! # The grading entry minus its split scalar acts by the orbit entry difference -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment
open scoped TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q) (a : End ℂ V)
    {S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
    [Module S U] [IsScalarTower ℂ S U]

/-- The grading entry minus its split scalar acts by the orbit entry difference. -/
theorem orbit_grading_operator (i : V × V) (g : G) (x : U) :
    read (orbitGradingLinear Q i) ((1 : S) ⊗ₜ[ℂ] (s.rep g).conj a) • x -
        orbitGradingLinear Q i a • x =
      (orbitPointEntry s a i).val g • x := by
  rw [orbit_grading_pure, IsScalarTower.algebraMap_smul, orbit_grading_difference, sub_smul]

end BMSZ.Theory.LeviExtension.CompactBase
