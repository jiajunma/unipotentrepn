import CombUnipotent.Howe.ProjectionConclusion
import CombUnipotent.Howe.CenterTwo

/-!
# Testing a singleton by an integrated pure tensor

For the actual two twists and chosen Haar measure, reduce support
on all predicted signed points to the existence of a single nonzero
integral. In height two the previous label already agrees with the
integral one, so the compact phase test applies to this exact source.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open Orbit.MYD _root_.ACResult

variable (P : Choices) {x y : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)

theorem singleton_test (u : ∃ E, p.cycle = MYD.generator E)
    (d : ∀ M, Visible (X := row_rep P p) (paintCycles p) M) :
    Meets p (operators (afterIntegral p D)) ↔
    ∃ x t y v, (∫ g, D.J (inputAction p (prior P p) g x) y * Q.ω.coeff (1,g) t v ∂m) ≠ 0 := by
  refine ⟨point_nonzero P p D,fun n ↦ ?_⟩
  obtain ⟨_,_,c⟩ := singleton_projection p P u d (project P p D)
    (project_equivariant P p D) (project_open P p D) (project_onto P p D) (D.nonzero_iff.mpr n)
  exact (quotient_points p P (Y := afterIntegral p D)
    ⟨_,project_equivariant P p D,project_onto P p D,project_open P p D⟩).mpr c

variable (p : Paint [x,y])
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)
  (k : p.kind = .Dstar ∨ (p.kind = .D ∧ p.sign.1 = p.sign.2) ∨
    (p.kind = .M ∧ x ≠ y ∧ AdjacentSigns p))
include k

theorem two_integral_test :
    ∃ x t y v, (∫ g, D.J (inputAction p (prior P p) g x) y * Q.ω.coeff (1,g) t v ∂m) ≠ 0 :=
  (integral_simple_test p D ((integral_first P p.tail).trans (tail_label P p))).mp
    ((integral_iterates p).simple_iff.mpr (two_occupied p k).2)

theorem two_head :
    (afterIntegral p D).Simple ∧ Unitarizable (afterIntegral p D) ∧
    ∀ N : Invariant (operators (row_rep P p)),
      MaximalIn (whole (operators (row_rep P p))) N ↔ N.val = (project P p D).ker := by
  obtain ⟨s,u,_,a⟩ := passes_analytic P p.tail (passes_first p.tail)
  obtain ⟨b,t,_⟩ := (step_head_test P p D s u a).mp (two_integral_test P p D k)
  have i := unitary_twist (post p) b
  obtain ⟨r,w⟩ := project_head P p D s i t.1
  exact ⟨r,i,w⟩

theorem two_points (d : ∀ M, Visible (X := row_rep P p) (paintCycles p) M) :
    Meets p (operators (afterIntegral p D)) :=
  (singleton_test P p D (two_occupied p k).1 d).mpr (two_integral_test P p D k)

end BMSZ.Theory.Paper.Howe
