import CombUnipotent.Theory.MixedBoundMatrixProjection

/-! # Projection dimension of the associated variety equals growth degree -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {S : ClassicalGroup} {R : Type} [Ring R] [Algebra ℂ R]
  {D : Directions S.G R} (v : Realization S D)
attribute [local instance 2000] LieRing.ofAssociativeRing
variable (I : TwoSidedIdeal R)


def projectionDimension {V : Type} [AddCommGroup V] [Module ℂ V]
    (U : Set (End ℂ V)) : ℕ := sSup {k | projects U k}

theorem bounded_projection : BddAbove {k | projects (variety v I) k} := by
  obtain ⟨n,hn⟩ := finite_growth (PBW v) I
  exact ⟨n,fun k hk ↦ (growth_matrix v I n).mp hn k hk⟩

theorem projection_bound (k : ℕ) (h : projects (variety v I) k) :
    k ≤ projectionDimension (variety v I) :=
  le_csSup (bounded_projection v I) h

theorem growth_by_dimension (n : ℕ) :
    Growth I n ↔ projectionDimension (variety v I) ≤ n := by
  rw [growth_matrix]
  exact ⟨fun h ↦ csSup_le' fun k hk ↦ h k hk,
    fun h k hk ↦ (projection_bound v I k hk).trans h⟩

theorem growth_at_dimension :
    Growth I (projectionDimension (variety v I)) :=
  (growth_by_dimension v I _).mpr le_rfl

theorem dimension_mono {J : TwoSidedIdeal R} (h : variety v I ⊆ variety v J) :
    projectionDimension (variety v I) ≤ projectionDimension (variety v J) := by
  apply csSup_le'
  rintro k ⟨a,ha⟩
  exact projection_bound v J k ⟨a,fun p hp ↦ ha p fun x hx ↦ hp x (h hx)⟩

theorem dimension_quotient {J : TwoSidedIdeal R} (h : I ≤ J) :
    projectionDimension (variety v J) ≤ projectionDimension (variety v I) :=
  (growth_by_dimension v J _).mp ((growth_at_dimension v I).quotient h)

end BMSZ.Theory.MixedBound
