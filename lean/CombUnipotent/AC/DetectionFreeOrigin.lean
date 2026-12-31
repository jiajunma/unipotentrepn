import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.WitnessDimension
import CombUnipotent.AC.TopDetectionCycle
import CombUnipotent.AC.DetectionFree

noncomputable section
namespace BMSZ.AC.HC.Projection
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}
  [FiniteDimensional ℂ V] {xs : DualPart}
open BMSZ.Theory.Annihilator Counting.Continuation
attribute [local instance 2000] LieRing.ofAssociativeRing

/-- A zero-dimensional stratum requires no estimate on the kernel annihilator. -/
theorem injective_of_equal_ranks_at_zero
    (p : Projection M N) (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (F : Filtration M) (U : Filtration N)
    (hb : M.bounded xs)
    (eq : complexRank (orbitBundles (dualCover s) xs) (U.targetCycle hs xs) = complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs))
    (hz : AV.DualSpace.dim (tracePoint Q '' shape Q xs) = 0) :
    Function.Injective p.p := by
  apply injective_of_equal_ranks p hs hx F U hb eq
  intro _
  rw [hz]
  exact Nat.zero_le _

end BMSZ.AC.HC.Projection
