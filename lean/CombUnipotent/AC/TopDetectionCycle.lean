import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.TopClass
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.Homogeneous.ExtendedRank
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.FibreMove
import CombUnipotent.AC.Zeroth
import CombUnipotent.AC.TopDetectionZero
import CombUnipotent.AC.TopDetectionIntegral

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

/-- A top point in the symbol support is detected by the actual complex cycle. -/
theorem cycle_detects_top
    (hs : ClassicalCover s) (hv : (Mixed.classes s xs).valid v)
    (hx : x ∈ Symbols.support Q M) (ht : x ∈ shape Q xs) : cycle hs xs v ≠ 0 := by
  intro h
  exact (value_ne_zero_of_support hv hx ht) ((cycle_zero_iff_value hs hv).mp h)

end BMSZ.AC.Bundles
