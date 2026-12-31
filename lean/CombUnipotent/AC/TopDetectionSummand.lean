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

/-- The actual stabilizer fibre contributes a nonnegative class. -/
theorem read_nonnegative [Module.Finite (Poly V) M] (d : Compatible s v) (hr : Rational s (compactOp d)) (i : (orbitRanks Q xs).points) : (0 : KGroup s xs) ≤ Stabilizer.read _ (Stabilizer.coordinates s) i (fun g x ↦ Stabilizer.representation d i g x) := by
  have := finite_fibre M ((orbitRanks Q xs).matrix i)
  rw [Stabilizer.read_action (regular_fibre d hr i)]
  exact Stabilizer.ofAction_nonneg (regular_fibre d hr i)

end BMSZ.AC.Bundles
