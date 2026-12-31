import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.TopClass
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.Homogeneous.ExtendedRank
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.FibreMove
import CombUnipotent.AC.Zeroth
import CombUnipotent.AC.TopDetectionAway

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

/-- Disjointness from the stratum implies the elementwise top vanishing criterion. -/
theorem topZero_of_disjoint (hd : Disjoint (Symbols.support Q M) (shape Q xs)) : TopZero Q xs M := by
  intro x hx hcols z
  have hxshape : x ∈ shape Q xs := ⟨hx.1, hcols⟩
  have hxnot : x ∉ Symbols.support Q M := by
    intro hxs
    exact Set.disjoint_left.mp hd hxs hxshape
  obtain ⟨p, hp, hev⟩ := exists_annihilator_off_support hx hxnot
  exact ⟨p, hev, (Module.mem_annihilator.mp hp) z⟩

end BMSZ.AC.Bundles
