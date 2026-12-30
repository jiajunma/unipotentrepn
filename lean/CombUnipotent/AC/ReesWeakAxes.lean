import CombUnipotent.AC.ReesCycleOperators
import CombUnipotent.Analysis.IntegralCycleReflectionReading

/-! # Weak readings on the two actual reductions of a line lattice -/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.Orbit.Levi BMSZ.AC.Orbit Cycle Cayley.KS
open scoped Fibres
open Analysis.SectionTen.HarishChandra
open OrbitFibre
open scoped TensorProduct

open Homogeneous hiding Poly

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {R : Type} [Ring R] [Algebra ℂ R]
    (ι : Affine.RingOf Q →ₐ[ℂ] R) (xs : DualPart)

/-- Read the ideal layers of the given reduction after restriction of
scalars along its actual symbol map. -/
def fibreReads (W : ModuleCat.{0} R) (w : SYD.Cycle) : Prop :=
  letI := Module.compHom W (algebraMap ℂ R)
  letI := Module.compHom W (ambient ι)
  letI : IsScalarTower ℂ (Poly V) W := complex_tower ι W
  (orbitRanks Q xs).reads W w

/-- A single cycle reads both reductions and every associated graded module.
Both full stabilizer classes forget to that same cycle. -/
def weakAgreement {G : Type} [Group G] {s : Cover G Q}
    {X : Type} [AddCommGroup X] [Module ℂ X] (N : HC s X)
    (W Y : ModuleCat.{0} R) (z : KGroup s xs) (z' : KGroup (dualCover s) xs) : Prop :=
  ∃ w : SYD.Cycle, Stabilizer.weak s (orbitRanks Q xs) z = w ∧
    Stabilizer.weak (dualCover s) (orbitRanks Q xs) z' = w ∧
    (∀ c, fibreReads ι xs W c ↔ c = w) ∧
    (∀ c, fibreReads ι xs Y c ↔ c = w) ∧
    ∀ T : HC.Filtration N, ∀ c, (orbitRanks Q xs).reads T.levels.Gr c ↔ c = w

end BMSZ.AC.Rees
