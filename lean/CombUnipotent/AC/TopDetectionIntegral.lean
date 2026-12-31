import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.TopClass
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.Homogeneous.ExtendedRank
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.FibreMove
import CombUnipotent.AC.Zeroth
import CombUnipotent.AC.TopDetectionFirst
import CombUnipotent.AC.TopDetectionReduced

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

/-- A supported point on the top stratum gives a nonzero integral class. -/
theorem value_ne_zero_of_support (hv : (Mixed.classes s xs).valid v)
    (hx : x ∈ Symbols.support Q M) (ht : x ∈ shape Q xs) :
    (Mixed.classes s xs).value v ≠ 0 := by
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  obtain ⟨hnoeth, ⟨m, hm⟩, d, hr⟩ := Mixed.domain_iff.mp hv
  haveI := hnoeth
  intro h
  have hle := reduced_le_value d hr hv hm
  rw [h] at hle
  exact reduced_ne_zero_of_support d hr hx ht
    (le_antisymm hle (Mixed.reduced_pos hr xs))

end BMSZ.AC.Bundles
