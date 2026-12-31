import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.TopClass
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.Homogeneous.ExtendedRank
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.FibreMove
import CombUnipotent.AC.Zeroth
import CombUnipotent.AC.TopDetectionNakayama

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

/-- A finite symbol module has nonzero residual fibre at every support point. -/
theorem nontrivial_fibre_of_support [Module.Finite (Poly V) M] (hx : x ∈ Symbols.support Q M) : Nontrivial (Fibre M x) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro h
  obtain ⟨p, hp, hpx⟩ := annihilator_of_zero_fibre h
  have hzero := hx.2 p hp
  rw [hpx] at hzero
  exact one_ne_zero hzero

end BMSZ.AC.Bundles
