import CombUnipotent.Howe.CenterTower
import CombUnipotent.Howe.ProjectionTwoLower
import CombUnipotent.Howe.PairCoordinates

/-!
# The integral projection using single-group charts

Use the unique compact-finite action of the full smooth row.
The remaining conditions are the point test and the PBW lower bound. In the three
height-two ranges the point test follows from the known nonvanishing
and singleton results. Neither statement assumes an operator
comparison along the history.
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

open GoodOscillator BMSZ.Howe.CenterTransfer BMSZ.Howe.JointTest

open BMSZ.AC Orbit.MYD _root_.ACResult

variable (e : StandardCharts) {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (P : Choices)
  {Z : Type} {z : centerAt (atCover p) Z}
  {c : (nativeModel (atCover p)).HarishChandra z} (hc : StandardCenter c)
  (lo : quotientLower p (rowEquations p z))

theorem row_coordinates :
    ∃! M : HC (rowSheet p) (FinitePart (TargetGroup p) (operators (row_rep P p))),
      RealizesFinite (atCover p) (operators (row_rep P p)) M
        (FinitePart (TargetGroup p) (operators (row_rep P p))).subtype ∧ M.FiniteLength :=
  target_coordinates (pair (row_pair p)) (row_smooth P p)

include e hc lo

theorem standard_detects (U : Invariant (operators (row_rep P p))) :
    Visible (X := row_rep P p) (paintCycles p) U := by
  obtain ⟨M,⟨r,_⟩,_⟩ := row_coordinates p P
  exact detects_from_lower p P r lo (standard_character e p hc P) U

theorem standard_terminal {i : Index} (a : Iterates p i)
    (h : Meets p (operators (repAt p i))) :
    row P p = i ∧ (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (TargetGroup p).native.defining (operators (row_rep P p)) ∧
    HasOrder (atCover p) (row_rep P p) (order p) ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle :=
  terminal_agreement p P a h (standard_detects e p P hc lo)

variable {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)

theorem standard_projection (h : Meets p (operators (afterIntegral p D))) :
    (project P p D).ker = ⊥ ∧
    D.matrix.form.ker = differences Q.ω (inputAction p (prior P p)) ∧
    ∃ l : Action.Match (row_rep P p) (afterIntegral p D), l.f = project P p D ∧
      ∀ y, l.f (fullClass P p Q y) = D.matrix.form.ker.mkQ y := by
  obtain ⟨M,⟨r,_⟩,_⟩ := row_coordinates p P
  exact projection_lower p P r lo c (standard_history e p hc) D h

omit hc lo in
theorem standard_two_projection {y : ℕ} (q : Paint [x,y])
    {V : Type} {u : centerAt (atCover q) V} {b : (nativeModel (atCover q)).HarishChandra u}
    (hb : StandardCenter b)
    (hl : quotientLower q (rowEquations q u))
    (k : q.kind = .Dstar ∨ (q.kind = .D ∧ q.sign.1 = q.sign.2) ∨
      (q.kind = .M ∧ x ≠ y ∧ AdjacentSigns q))
    {R : SchrödingerPair (TargetGroup q) (SourceGroup q)}
    {n : Measure (SourceGroup q).G} [n.IsHaarMeasure] (E : StepData q R (prior P q) n) :
    (project P q E).ker = ⊥ ∧
    E.matrix.form.ker = differences R.ω (inputAction q (prior P q)) ∧
    ∃ l : Action.Match (row_rep P q) (afterIntegral q E), l.f = project P q E ∧
      ∀ w, l.f (fullClass P q R w) = E.matrix.form.ker.mkQ w :=
  standard_projection e q P hb hl E (two_points P q E k (standard_detects e q P hb hl))

end BMSZ.Theory.Paper.Howe
