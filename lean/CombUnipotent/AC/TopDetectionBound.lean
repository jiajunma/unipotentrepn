import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.TopClass
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.Homogeneous.ExtendedRank
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.FibreMove
import CombUnipotent.AC.Zeroth
import CombUnipotent.AC.TopDetectionSummand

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

/-- Every representative contribution is bounded above by the full reduced class. -/
theorem read_le_reduced [Module.Finite (Poly V) M] (d : Compatible s v) (hr : Rational s (compactOp d)) (i : (orbitRanks Q xs).points) :
    Stabilizer.read _ (Stabilizer.coordinates s) i (fun g x ↦ Stabilizer.representation d i g x) ≤ reducedClass d xs := by
  unfold reducedClass
  exact Finset.single_le_sum (fun j _ ↦ read_nonnegative d hr j) (Finset.mem_univ i)

end BMSZ.AC.Bundles
