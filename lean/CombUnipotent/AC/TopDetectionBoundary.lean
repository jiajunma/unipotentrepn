import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.TopClass
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.Homogeneous.ExtendedRank
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.FibreMove
import CombUnipotent.AC.Zeroth
import CombUnipotent.AC.TopDetectionCriterion
import CombUnipotent.AC.TopDetectionTopZero

noncomputable section
namespace BMSZ.AC.Bundles
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS Orbit.Levi
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {M : Type} [AddCommGroup M] [Module (Poly V) M] {v : G → M →+ M}
  {x y : Module.End ℂ V}

/-- The elementwise vanishing condition is both sufficient and necessary on a valid symbol module. -/
theorem cycle_zero_iff_topZero
    (hs : ClassicalCover s) (hv : (Mixed.classes s xs).valid v) :
    cycle hs xs v = 0 ↔ TopZero Q xs M := by
  constructor
  · intro h
    exact topZero_of_disjoint ((cycle_zero_iff_disjoint hs hv).mp h)
  · intro h
    exact vanish_top hs hv h

end BMSZ.AC.Bundles
