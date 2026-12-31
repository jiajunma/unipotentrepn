import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.DetectionRank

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

/-- One projection loses no equivariant class precisely when it loses no ranks. -/
theorem rank_iff_cycle (p : Projection M N) (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (F : Filtration M) (hF : F.Supported xs) (U : Filtration N) (K : Filtration (sub p.respects.ker)) :
    complexRank (orbitBundles (dualCover s) xs) (U.targetCycle hs xs) =
      complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs) ↔
      U.targetCycle hs xs = F.targetCycle hs xs := by
  constructor
  · intro h
    have hK := (kernel_class_of_rank p hs hx F hF U K h).2.2
    have hform := (p.formula hs hx F hF U K).2.2
    rw [hK, add_zero] at hform
    exact hform.symm
  · intro h
    exact congrArg (fun c => complexRank (orbitBundles (dualCover s) xs) c) h

end BMSZ.AC.HC.Projection
