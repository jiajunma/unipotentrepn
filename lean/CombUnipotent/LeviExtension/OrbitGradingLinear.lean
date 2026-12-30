import CombUnipotent.LeviExtension.OrbitPointEntry
import CombUnipotent.LeviExtension.EffectiveOrbit

/-! # The linear coordinate corresponding to a matrix entry of the grading -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment
open scoped TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q) (a : End ℂ V)

/-- The linear coordinate corresponding to a matrix entry of the grading. -/
def orbitGradingLinear (Q : ClassicalSpace V) (i : V × V) : Coordinate V :=
  (Q.B.flip i.2).comp (LinearMap.applyₗ i.1)

end BMSZ.Theory.LeviExtension.CompactBase
