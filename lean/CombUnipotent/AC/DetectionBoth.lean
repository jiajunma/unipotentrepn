import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.DetectionTwice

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

/-- Equal endpoint ranks force vanishing of both kernel classes. -/
theorem both_classes (p : Projection M N) (q : Projection N R) (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (F : Filtration M) (hF : F.Supported xs) (U : Filtration N) (A : Filtration R) (K : Filtration (sub p.respects.ker)) (D : Filtration (sub q.respects.ker)) (eq : complexRank (orbitBundles (dualCover s) xs) (A.targetCycle hs xs) = complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs)) :
    D.targetCycle hs xs = 0 ∧ K.targetCycle hs xs = 0 := by
  obtain ⟨hKsupp, hDsupp, hAsupp, hdiff⟩ :=
    two_differences p q hs hx F hF U A K D
  have hKact : K.targetCycle hs xs ∈
      Homogeneous.actual (orbitBundles (dualCover s) xs) :=
    K.actual_target hs hKsupp
  have hDact : D.targetCycle hs xs ∈
      Homogeneous.actual (orbitBundles (dualCover s) xs) :=
    D.actual_target hs hDsupp
  have hsumact : D.targetCycle hs xs + K.targetCycle hs xs ∈
      Homogeneous.actual (orbitBundles (dualCover s) xs) :=
    Homogeneous.actual_add hDact hKact
  have hrank : complexRank (orbitBundles (dualCover s) xs)
      (D.targetCycle hs xs + K.targetCycle hs xs) = 0 := by
    rw [← hdiff, map_sub, eq]
    exact sub_self _
  have hsumzero : D.targetCycle hs xs + K.targetCycle hs xs = 0 :=
    Homogeneous.actual_rank_zero hsumact hrank
  have hDzero : D.targetCycle hs xs = 0 :=
    Homogeneous.actual_pointed hDact hKact hsumzero
  have hKzero : K.targetCycle hs xs = 0 := by
    rw [hDzero, zero_add] at hsumzero
    exact hsumzero
  exact ⟨hDzero, hKzero⟩

end BMSZ.AC.HC.Projection
