import CombUnipotent.Howe.ProjectionSubcycle

/-!
# Geometric upper bound on the chosen full lift

The only cycle supplied here belongs to the preceding row. Apply
the full geometric bound on the actual normalized pair. The bound
uses no lower estimate, nonzero output, primitive ideal data or
infinitesimal character transfer.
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

open Orbit.MYD _root_.ACResult Module
variable (P : Choices) {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))

variable (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))

abbrev paintCycles {ys : DualPart} (q : Paint ys) := diagramCycles q q.kind

variable {u : MarkedCycle}

theorem prior_cycle :
    (diagramCycles p.tail p.kind.dual).has (operators (prior P p)) u ↔
    (paintCycles p.tail).has (operators (row_rep P p.tail)) u := by
  rw [prior,← p.dual]
  rfl

variable (h : 2 ≤ (TargetGroup p).sig.dim)
  (hc : (paintCycles p.tail).has (operators (row_rep P p.tail)) u)

include hc

theorem pre_cycle :
    (diagramCycles p.tail p.kind.dual).has (inputAction p (prior P p))
      (inputMap p.before u) :=
  input_characters p ((prior_cycle P p).mpr hc)

include h

theorem full_dominated :
    FamilyBounds.Bound Q.target (SquareRoot.orbit p) Q.ω (inputAction p (prior P p))
      (rawLift p (inputMap p.before u)) := by
  have a : CasselmanWallach Q.source (operators (prior P p)) := tail_smooth P p
  have := a.poly
  have := a.count
  have u := pre_cycle P p hc
  exact FamilyBounds.bound Q.target Q.source Q.dual Q.model Q.normalized
    (row_partition p h) (row_regular p h) (row_size p h) u.1.2.1
    (by rw [row_descent p h]; exact u.2)

theorem raw_upper :
    Upper (rowCycles p) Q.ω (inputAction p (prior P p)) (rawLift p (inputMap p.before u)) := by
  have a : CasselmanWallach Q.source (operators (prior P p)) := tail_smooth P p
  have := a.poly
  have := a.count
  exact FamilyBounds.Bound.upper Q.target Q.dual (FamilyBounds.line_reading Q.target _)
    (full_dominated P p Q h hc)

theorem propagate_upper (le : u ≤ p.tail.cycle) :
    ∃ v, (paintCycles p).has (operators (row_rep P p)) v ∧ v ≤ p.cycle := by
  have := (tail_smooth P p).poly
  let Q₀ := P (row_pair p)
  obtain ⟨v,w,a,b,c⟩ := raw_upper P p Q₀ h hc
  have ht := output_characters p a
  let f := BMSZ.Howe.SmoothTower.comparison P p Q₀ (tail_smooth P p) (tail_label P p)
  refine ⟨outputMap p.after v,match_reading (paintCycles p) f ht,?_⟩
  have e := pre_cycle P p hc
  have d := raw_dominance p h
    ((diagramCycles p.tail p.kind.dual).effective e) ((input_strict p.before).monotone le)
  exact ((output_strict p.after).monotone ((b.trans c).trans d)).trans_eq (raw_formula p h)

end BMSZ.Theory.Paper.Howe
