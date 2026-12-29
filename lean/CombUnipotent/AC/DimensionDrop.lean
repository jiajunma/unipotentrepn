import CombUnipotent.AC.OrbitProjection
import CombUnipotent.AC.BoundaryRelation
import CombUnipotent.AC.HalfDimension

/-! # Strict dimension drop and the half-dimension estimate conditional only on orbit dimensions -/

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

/-- Issue 214 under the polynomial bound in Issue 213. -/
theorem drop (h : OrbitDimension Q) : DimensionDrop Q := by
  intro ys hy T hT hc hd
  obtain ⟨x,hx⟩ := hy
  obtain ⟨_,_,hr,ht⟩ := h x hx.1
  rw [← shape_orbit hx] at hr ht
  rw [hr]
  refine lt_of_dense (hT.image _) fun n a ha ↦ ?_
  exact lt_of_not_ge fun hh ↦ no_dominant ht hh hc hd (test a) (regular_test a)
    (test_iff.mp ha)

/-- No bound for the ambient variety of a module is used here. -/
theorem strict_of_dimensions (h : OrbitDimension Q) : StrictBoundary Q :=
  strict_of_finite (half_rank Q) (finite_pieces Q) h (drop h)

end BMSZ.AC.Boundary
