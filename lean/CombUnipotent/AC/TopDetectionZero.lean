import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.TopClass
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.Homogeneous.ExtendedRank
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.FibreMove
import CombUnipotent.AC.Zeroth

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

/-- Vanishing after extension reflects vanishing of the effective integral class. -/
theorem cycle_zero_iff_value (hs : ClassicalCover s) (hv : (Mixed.classes s xs).valid v) :
    cycle hs xs v = 0 ↔ (Mixed.classes s xs).value v = 0 := by
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  exact Homogeneous.extend_vanishes hs ((Mixed.classes s xs).positive hv)

end BMSZ.AC.Bundles
