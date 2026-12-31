import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.TopClass
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.Homogeneous.ExtendedRank
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.FibreMove
import CombUnipotent.AC.Zeroth
import CombUnipotent.AC.TopDetectionCriterion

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

/-- Nonvanishing of the cycle supplies a point on the stratum. -/
theorem cycle_ne_iff_meets (hs : ClassicalCover s) (hv : (Mixed.classes s xs).valid v) :
    cycle hs xs v ≠ 0 ↔ ∃ x ∈ Symbols.support Q M, x ∈ shape Q xs := by
  rw [ne_eq, cycle_zero_iff_disjoint hs hv, Set.not_disjoint_iff]

end BMSZ.AC.Bundles
