import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.DetectionBoth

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

/-- Equality of the outer ranks propagates to both projections. -/
theorem step_ranks (p : Projection M N) (q : Projection N R) (hs : ClassicalCover s)
    (hx : (shape Q xs).Nonempty) (F : Filtration M) (hF : F.Supported xs)
    (U : Filtration N) (A : Filtration R) (K : Filtration (sub p.respects.ker))
    (D : Filtration (sub q.respects.ker))
    (eq : complexRank (orbitBundles (dualCover s) xs) (A.targetCycle hs xs) =
      complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs)) :
    complexRank (orbitBundles (dualCover s) xs) (U.targetCycle hs xs) =
        complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs) ∧
      complexRank (orbitBundles (dualCover s) xs) (A.targetCycle hs xs) =
        complexRank (orbitBundles (dualCover s) xs) (U.targetCycle hs xs) := by
  obtain ⟨hD, hK⟩ := both_classes p q hs hx F hF U A K D eq
  obtain ⟨_, hU, hFU⟩ := p.formula hs hx F hF U K
  obtain ⟨_, _, hUA⟩ := q.formula hs hx U hU A D
  have hFU' : F.targetCycle hs xs = U.targetCycle hs xs := by
    simpa [hK] using hFU
  have hUA' : U.targetCycle hs xs = A.targetCycle hs xs := by
    simpa [hD] using hUA
  constructor
  · exact congrArg (fun c => complexRank (orbitBundles (dualCover s) xs) c) hFU'.symm
  · exact congrArg (fun c => complexRank (orbitBundles (dualCover s) xs) c) hUA'.symm

end BMSZ.AC.HC.Projection
