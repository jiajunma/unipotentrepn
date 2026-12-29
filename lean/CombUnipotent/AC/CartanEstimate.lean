import CombUnipotent.AC.TangentTests
import CombUnipotent.AC.GroupBound
import CombUnipotent.AC.CompactRank

/-! # Strict half dimension on every subset of the Cartan boundary -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}

variable [FiniteDimensional ℂ V]

/-- Issue 213. The full isometry group acts even in very even type. -/
theorem dimensions (Q : ClassicalSpace V) : OrbitDimension Q :=
  orbit_dimensions (group_bound Q) (tangent_coordinates Q)
    (group_bound (Isometry.positive Q)) (tangent_coordinates (Isometry.positive Q))

/-- Issue 214. The boundary subset need not be invariant or closed. -/
theorem strict_drop (Q : ClassicalSpace V) : DimensionDrop Q :=
  drop (dimensions Q)

/-- Issue 192. This estimate uses no representation of the pair. -/
theorem strict_boundary (Q : ClassicalSpace V) : StrictBoundary Q :=
  strict_of_dimensions (dimensions Q)

end BMSZ.AC.Boundary
