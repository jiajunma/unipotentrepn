import CombUnipotent.Analysis.IntegralTenSchur

/-! # The source conditions for the doubling argument along (3.16) -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}
namespace Theta
variable (T : Theta S X x)

variable (P : Program S A) (b : Witness X)

/-- Input to the comparison. Both the untwisted and the selected
representation, and the two strict inequalities on the same exponent,
are produced from the induction hypothesis. -/
structure Source : Prop where
  nonzero : Nontrivial X.E
  base : A.cycles.has X.π A.cycle
  base_simple : Positive.Irreducible (fun g ↦ (X.π g).toLinearMap)
  base_genuine : Genuine A.native.defining X.π
  twisted : A.cycles.has T.input (SectionTen.source A.cycle P.before)
  simple : Positive.Irreducible (fun g ↦ (T.input g).toLinearMap)
  genuine : Genuine A.native.defining T.input
  unitary : UnitaryForm (fun g ↦ T.input g) (realize b.pair b.conjugation)
  bound : Bounded A.native.geometry A.sig.kind.mult A.order A.native.profile T.input b.pair
  over : A.sig.kind.nu A.sig.dim + A.sig.kind.extra - S.sig.dim < A.order
  doubling : -S.sig.kind.p₀ S.sig.dim A.sig.dim - 1 < A.order
  integral : Nonempty (T.Integral b)

theorem source_data (c : T.Twists P) (hp : Predecessor A) (r : Result X) :
    T.Source P b := by
  obtain ⟨ho,hd⟩ := T.descent.over hp
  exact ⟨r.nonzero,r.cycle,r.simple,r.genuine,c.cycle r,T.input_simple r.simple,
    T.input_genuine r.genuine,twist_unitary T.before b.form,T.bound_input b,ho,hd,
    T.integral_exists b hp⟩

/-- Availability of the ambient sequence and the geometric data for
one realization of the specified source. -/
def ComparisonData : Prop :=
  (∃ b : Witness X, T.Source P b) → ∃ b : Witness X, Nonempty (T.Ambient P b)

theorem comparison_step (d : T.Theory) (c : T.Twists P)
    (k : T.ComparisonData P) (hp : Predecessor A) (r : Result X) (hu : UniqueMetric X) :
    Result T.rep ∧ ∀ (b : Witness X) (I : T.Integral b), T.Identifies I := by
  obtain ⟨a⟩ := r.unitary
  obtain ⟨b,⟨m⟩⟩ := k ⟨a,T.source_data P a c hp r⟩
  refine ⟨(m.advance c d hp r).1,fun w I ↦ ?_⟩
  exact (T.induction_step d hp r (m.change hu c I)).2

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
