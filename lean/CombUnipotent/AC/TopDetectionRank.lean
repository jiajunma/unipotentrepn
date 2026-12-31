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

/-- The weak rank at the representative makes a nonzero fibre visible. -/
theorem read_ne_zero [Module.Finite (Poly V) M] (d : Compatible s v) (hr : Rational s (compactOp d)) (i : (orbitRanks Q xs).points) (hn : Nontrivial (Fibre M ((orbitRanks Q xs).matrix i))) :
    Stabilizer.read _ (Stabilizer.coordinates s) i (fun g x ↦ Stabilizer.representation d i g x) ≠ (0 : KGroup s xs) := by
  have := finite_fibre M ((orbitRanks Q xs).matrix i)
  haveI := hn
  rw [Stabilizer.read_action (regular_fibre d hr i)]
  intro h
  have hw := Stabilizer.weak_ofAction (regular_fibre d hr i)
  rw [h, map_zero] at hw
  have hz : (finrank ℂ (Fibre M ((orbitRanks Q xs).matrix i)) : ℤ) = 0 :=
    Finsupp.single_eq_zero.mp hw.symm
  have hpos : 0 < finrank ℂ (Fibre M ((orbitRanks Q xs).matrix i)) :=
    Module.finrank_pos
  have hpos' : (0 : ℤ) < (finrank ℂ (Fibre M ((orbitRanks Q xs).matrix i)) : ℤ) := by
    exact_mod_cast hpos
  omega

end BMSZ.AC.Bundles
