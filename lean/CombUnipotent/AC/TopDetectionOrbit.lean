import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.TopClass
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.Homogeneous.ExtendedRank
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.FibreMove
import CombUnipotent.AC.Zeroth
import CombUnipotent.AC.TopDetectionMove
import CombUnipotent.AC.TopDetectionFibre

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
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M]

/-- Some chosen orbit representative has nontrivial fibre when the support meets the stratum. -/
theorem exists_nontrivial_representative [Module.Finite (Poly V) M] (d : Compatible s v) (hx : x ∈ Symbols.support Q M) (ht : x ∈ shape Q xs) : ∃ i : (orbitRanks Q xs).points, Nontrivial (Fibre M ((orbitRanks Q xs).matrix i)) := by
  obtain ⟨i, ⟨a, ha, he⟩, hu⟩ := orbitRanks_unique hx.1 ht.2
  obtain ⟨g, rfl⟩ := s.onto a ha
  exact ⟨i, nontrivial_across d he (nontrivial_fibre_of_support hx)⟩

end BMSZ.AC.Bundles
