import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.WitnessDimension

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

/-- A zero kernel class with the stated top-point comparison excludes the top stratum. -/
theorem avoids_stratum (p : Projection M N) (hs : ClassicalCover s)
    (K : Filtration (sub p.respects.ker))
    (htop : (∃ x ∈ Symbols.support Q K.levels.Gr, x ∈ shape Q xs) →
      K.targetCycle hs xs ≠ 0)
    (hz : K.targetCycle hs xs = 0) :
    Disjoint (Symbols.support Q K.levels.Gr) (shape Q xs) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  exact (htop ⟨x, hx, hx'⟩) hz

end BMSZ.AC.HC.Projection
