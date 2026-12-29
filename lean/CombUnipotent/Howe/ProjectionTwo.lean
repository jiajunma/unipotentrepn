import CombUnipotent.Howe.ProjectionOccupied

/-!
# Pairing, actual projection and pure tensor detection at height two

The two signs and the original pairing remain fixed. In the indicated
phase ranges use the one-row theorem on the preceding action. The
central operator and primitive ideal inputs below are independent
of the integral quotient, the projected metric and its exponent.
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

open GoodOscillator Orbit.MYD _root_.ACResult

variable (P : Choices) {x y : ℕ} (p : Paint [x,y])
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)

theorem two_margins :
    0 < ActualMargins.first (TargetGroup p).sig (SourceGroup p).sig (order p.tail) ∧
    D.InputBound (order p.tail) ∧
    Overconvergent (TargetGroup p) (SourceGroup p) (inputAction p (prior P p)) D.J ∧
    (SourceGroup p).sig.kind.nu (SourceGroup p).sig.dim + (SourceGroup p).sig.kind.extra ≤
      (TargetGroup p).sig.dim :=
  prior_bounds P p D ((prior_order P p).mpr (passes_analytic P p.tail (passes_first p.tail)).2.2.2)

variable (k : p.kind = .Dstar ∨ (p.kind = .D ∧ p.sign.1 = p.sign.2) ∨
    (p.kind = .M ∧ x ≠ y ∧ AdjacentSigns p))
  {Z : Type} {z : centerAt (atCover p) Z}
  (h : (nativeModel (atCover p)).HarishChandra z) (t : AlongCenters p h)
  (I : Set (rowAlgebra p))
  (pr : PolynomialImage.Annihilators (centralStage p z I) (paintedPaths p) (paintedRanks p))
include k t pr

theorem two_pure_test :
    ∀ v, v ∈ differences Q.ω (inputAction p (prior P p)) ↔
      ∀ y t, D.matrix.form v (pureTensor y t) = 0 :=
  description_of_radical P p D z I pr (history_character p P h t)
    (two_points P p D k (history_detects p P h t I pr))

theorem two_conclusion :
    ∃ (a : HasOrder Q.source (prior P p) (order p.tail))
      (H : Positive.Form (prior P p).V)
      (u : Positive.UnitaryForm (fun g ↦ operators (prior P p) g) H),
    let L : Pairing (afterIntegral p D).V (rightStep p D).V := Pairing.reduce D.matrix.form
    let J := L.comp (project P p D).toLinearMap
    Conclusion (rowCycles p) p.cycle (operators (row_rep P p)) (rowDiff P p) I
      (TargetGroup p).native.geometry (TargetGroup p).sig.kind.mult (order p)
      (TargetGroup p).native.profile (operators (rightStep p D)) J (fullMetric P p D a u) ∧
    (afterIntegral p D).Simple ∧
    D.matrix.form.ker = differences Q.ω (inputAction p (prior P p)) ∧
    ∃ l : Action.Match (row_rep P p) (afterIntegral p D), l.f = project P p D := by
  obtain ⟨s,b,_,a⟩ := passes_analytic P p.tail (passes_first p.tail)
  obtain ⟨H,u⟩ := (form_iff _).mp ((prior_unitary P p).mpr b)
  exact ⟨(prior_order P p).mpr a,H,u,point_conclusion P p D z I s _ u pr
    (history_character p P h t) (two_points P p D k (history_detects p P h t I pr))⟩

end BMSZ.Theory.Paper.Howe
