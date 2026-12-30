import CombUnipotent.Howe.CoreIntrinsic

/-! # Detection, the projection and the radical using only the paper ideal -/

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

open JAMS JAMS.Family UniversalEnvelopingAlgebra
open scoped Matrix.Norms.Operator

open Orbit.MYD _root_.ACResult FamilyBounds Orbit.Levi
open BMSZ.AC Counting.Continuation BMSZ.Theory.Annihilator
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (P : Choices)
  (lo : traceDimension p (stratum p) ≤ AV.DualSpace.dim (rowVariety p (rowIdeal p)))

include lo

theorem ideal_detects (U : Invariant (operators (row_rep P p))) :
    Visible (X := row_rep P p) (paintCycles p) U :=
  native_detects p P (rowBasis p) ((rowIdeal_lower p _).mpr lo) U

theorem ideal_terminal {i : Index} (a : Iterates p i)
    (h : Meets p (operators (repAt p i))) :
    row P p = i ∧ (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (TargetGroup p).native.defining (operators (row_rep P p)) ∧
    HasOrder (atCover p) (row_rep P p) (order p) ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle :=
  terminal_agreement p P a h (ideal_detects p P lo)

variable {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)

theorem ideal_projection (h : Meets p (operators (afterIntegral p D))) :
    (project P p D).ker = ⊥ ∧
    D.matrix.form.ker = differences Q.ω (inputAction p (prior P p)) ∧
    ∃ l : Action.Match (row_rep P p) (afterIntegral p D), l.f = project P p D ∧
      ∀ y, l.f (fullClass P p Q y) = D.matrix.form.ker.mkQ y :=
  native_projection p P (rowBasis p) ((rowIdeal_lower p _).mpr lo) D h

omit lo in
theorem top_projection
    (inclusion : tracePoint (TargetGroup p).space '' stratum p ⊆ rowVariety p (rowIdeal p))
    (h : Meets p (operators (afterIntegral p D))) :
    (project P p D).ker = ⊥ ∧
    D.matrix.form.ker = differences Q.ω (inputAction p (prior P p)) ∧
    ∃ l : Action.Match (row_rep P p) (afterIntegral p D), l.f = project P p D ∧
      ∀ y, l.f (fullClass P p Q y) = D.matrix.form.ker.mkQ y :=
  ideal_projection p P (AV.DualSpace.dim_mono inclusion) D h

omit lo in
theorem ideal_two {y : ℕ} (q : Paint [x,y])
    (hl : traceDimension q (stratum q) ≤ AV.DualSpace.dim (rowVariety q (rowIdeal q)))
    (k : q.kind = .Dstar ∨ (q.kind = .D ∧ q.sign.1 = q.sign.2) ∨
      (q.kind = .M ∧ x ≠ y ∧ AdjacentSigns q))
    {R : SchrödingerPair (TargetGroup q) (SourceGroup q)}
    {n : Measure (SourceGroup q).G} [n.IsHaarMeasure] (E : StepData q R (prior P q) n) :
    row P q = integralRow q ∧ (row_rep P q).Simple ∧ Unitarizable (row_rep P q) ∧
    Genuine (TargetGroup q).native.defining (operators (row_rep P q)) ∧
    HasOrder (atCover q) (row_rep P q) (order q) ∧
    (paintCycles q).has (operators (row_rep P q)) q.cycle ∧
    (paintCycles q).has (operators (integralRep q)) q.cycle ∧
    (project P q E).ker = ⊥ ∧
    E.matrix.form.ker = differences R.ω (inputAction q (prior P q)) ∧
    ∃ l : Action.Match (row_rep P q) (afterIntegral q E), l.f = project P q E ∧
      ∀ w, l.f (fullClass P q R w) = E.matrix.form.ker.mkQ w := by
  obtain ⟨e,s,u,g,a,c,b⟩ := two_agree q P k (ideal_detects q P hl)
  exact ⟨e,s,u,g,a,c,b,ideal_projection q P hl E (two_points P q E k (ideal_detects q P hl))⟩

end BMSZ.Theory.Paper.Howe
