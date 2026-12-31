import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.TopClass
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.Homogeneous.ExtendedRank
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.FibreMove
import CombUnipotent.AC.Zeroth
import CombUnipotent.AC.TopDetectionCycle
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

/-- The actual complex cycle vanishes precisely off the top stratum. -/
theorem cycle_zero_iff_disjoint (hs : ClassicalCover s)
    (hv : (Mixed.classes s xs).valid v) :
    cycle hs xs v = 0 ↔ Disjoint (Symbols.support Q M) (shape Q xs) := by
  constructor
  · intro h
    rw [Set.disjoint_left]
    intro x hx hsx
    exact cycle_detects_top hs hv hx hsx h
  · intro h
    exact vanish_top hs hv (topZero_of_disjoint h)

end BMSZ.AC.Bundles
