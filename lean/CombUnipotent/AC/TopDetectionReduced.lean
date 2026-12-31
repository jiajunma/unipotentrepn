import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.TopClass
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.Homogeneous.ExtendedRank
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.FibreMove
import CombUnipotent.AC.Zeroth
import CombUnipotent.AC.TopDetectionOrbit
import CombUnipotent.AC.TopDetectionSummand
import CombUnipotent.AC.TopDetectionRank
import CombUnipotent.AC.TopDetectionBound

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

/-- The integral reduced class detects every intersection of the support with the stratum. -/
theorem reduced_ne_zero_of_support [Module.Finite (Poly V) M] (d : Compatible s v) (hr : Rational s (compactOp d)) (hx : x ∈ Symbols.support Q M) (ht : x ∈ shape Q xs) : reducedClass d xs ≠ 0 := by
  obtain ⟨i, hn⟩ := exists_nontrivial_representative (xs := xs) d hx ht
  have hge := read_nonnegative (xs := xs) d hr i
  have hle := read_le_reduced (xs := xs) d hr i
  have hne := read_ne_zero (xs := xs) d hr i hn
  intro hred
  rw [hred] at hle
  exact hne (le_antisymm hle hge)

end BMSZ.AC.Bundles
