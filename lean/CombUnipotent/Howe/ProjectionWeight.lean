import CombUnipotent.Howe.ProjectionPoints
import CombUnipotent.Howe.ProjectionTests
import CombUnipotent.Howe.ProjectionReading

/-!
# One numerical or geometric test on the integral action

In either test the full and integral readings are obtained in the
proof. A single positive linear statistic or the support on one
good filtration of the second action suffices.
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
variable (P : Choices) {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)

theorem integral_comparison_upper :
    ∃ v w, (rowCycles p).has (operators (row_rep P p)) v ∧
      (rowCycles p).has (operators (afterIntegral p D)) w ∧ w ≤ v ∧ v ≤ p.cycle := by
  obtain ⟨v,hv,le⟩ := full_upper P p
  obtain ⟨w,hw,b⟩ := theta_quotient_reading P p D hv
  exact ⟨v,w,hv,hw,b,le⟩

theorem weighted_criterion (W : MarkedCycle →+ ℤ)
    (pos : ∀ t : MarkedCycle, 0 ≤ t → t ≠ 0 → 0 < W t) :
    (∀ w, (rowCycles p).has (operators (afterIntegral p D)) w → W p.cycle ≤ W w) ↔
      (rowCycles p).has (operators (row_rep P p)) p.cycle ∧
      (rowCycles p).has (operators (afterIntegral p D)) p.cycle := by
  obtain ⟨v,w,hv,hw,b,le⟩ := integral_comparison_upper P p D
  constructor
  · intro h
    obtain ⟨e,f⟩ := theta_weighted_squeeze W pos b le (h w hw)
    exact ⟨e ▸ hv,f ▸ hw⟩
  rintro ⟨_,hi⟩ a ha
  exact (congrArg W ((rowCycles p).unique hi ha)).le

theorem degree_criterion :
    (∀ w, (rowCycles p).has (operators (afterIntegral p D)) w → total p.cycle ≤ total w) ↔
      (rowCycles p).has (operators (row_rep P p)) p.cycle ∧
      (rowCycles p).has (operators (afterIntegral p D)) p.cycle :=
  weighted_criterion P p D total.toAddMonoidHom
    (fun _ h n ↦ total_pos (lt_of_le_of_ne h n.symm))

theorem point_criterion :
    Meets p (operators (afterIntegral p D)) ↔
      (rowCycles p).has (operators (row_rep P p)) p.cycle ∧
      (rowCycles p).has (operators (afterIntegral p D)) p.cycle := by
  obtain ⟨v,w,hv,hw,b,le⟩ := integral_comparison_upper P p D
  rw [meets_iff p hw (b.trans le)]
  refine ⟨fun e ↦ ?_,fun h ↦ (rowCycles p).unique hw h.2⟩
  exact ⟨(le_antisymm le (e ▸ b : p.cycle ≤ v)) ▸ hv,e ▸ hw⟩

theorem point_radical (hd : Visible (X := row_rep P p) (rowCycles p) (rowKernel P p D))
    (h : Meets p (operators (afterIntegral p D))) :
    D.matrix.form.ker = differences Q.ω (inputAction p (prior P p)) := by
  obtain ⟨hf,hi⟩ := (point_criterion P p D).mp h
  exact (row_radical_iff P p D hf hi hd).mp rfl

theorem point_metric
    (a : HasOrder Q.source (prior P p) (order p.tail))
    {H : Positive.Form (prior P p).V}
    (u : Positive.UnitaryForm (fun g ↦ operators (prior P p) g) H)
    (hd : Visible (X := row_rep P p) (rowCycles p) (rowKernel P p D))
    (h : Meets p (operators (afterIntegral p D))) :
    let L : Pairing (afterIntegral p D).V (rightStep p D).V := Pairing.reduce D.matrix.form
    let J := L.comp (project P p D).toLinearMap
    Positive.UnitaryForm (fun g ↦ operators (row_rep P p) g) (fullMetric P p D a u) ∧
    Contragredient Q.target (operators (row_rep P p)) (operators (rightStep p D)) J ∧
    Bounded (TargetGroup p).native.geometry (TargetGroup p).sig.kind.mult (order p)
      (TargetGroup p).native.profile (operators (row_rep P p)) J :=
  theta_radical_metric P p D a u (point_radical P p D hd h)

end BMSZ.Theory.Paper.Howe
