import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.DetectionDifference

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

/-- Equality of complex orbit ranks kills the actual kernel class. -/
theorem kernel_class_of_rank (p : Projection M N) (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (F : Filtration M) (hF : F.Supported xs) (U : Filtration N) (K : Filtration (sub p.respects.ker)) (eq : complexRank (orbitBundles (dualCover s) xs) (U.targetCycle hs xs) = complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs)) :
    K.Supported xs ∧ U.Supported xs ∧ K.targetCycle hs xs = 0 := by
  obtain ⟨hK, hU, hdiff⟩ := cycle_difference p hs hx F hF U K
  refine ⟨hK, hU, ?_⟩
  apply Homogeneous.actual_rank_zero (K.actual_target hs hK)
  rw [← hdiff, map_sub, eq, sub_self]

end BMSZ.AC.HC.Projection
