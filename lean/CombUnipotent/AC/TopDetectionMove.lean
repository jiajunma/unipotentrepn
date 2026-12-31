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
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M]

/-- Residual nontriviality transports under conjugation by the full covering group. -/
theorem nontrivial_across (d : Compatible s v) {g : G} (he : (s.rep g).conj x = y) (hx : Nontrivial (Fibre M x)) : Nontrivial (Fibre M y) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Fibre M x)
  refine ⟨⟨across d he a, across d he b, ?_⟩⟩
  intro h
  exact hab ((Joint.across_bijective d he).1 h)

end BMSZ.AC.Bundles
