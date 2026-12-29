import CombUnipotent.Howe.ProjectionCoefficient
import CombUnipotent.Howe.ProjectionCentral

/-!
# The painted conclusion from a support test on the quotient

The full lift and its prescribed differential are fixed before
the input assumptions. The geometric test is made on just one
good filtration of the quotient. It asserts no equality of cycles.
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

variable {Z : Type} (z : Center (TargetGroup p).sig Z (rowAlgebra p)) (I : Set (rowAlgebra p))

theorem point_conclusion (s : (row_rep P p.tail).Simple)
    (a : HasOrder Q.source (prior P p) (order p.tail))
    {H : Positive.Form (prior P p).V}
    (u : Positive.UnitaryForm (fun g ↦ operators (prior P p) g) H)
    (pr : PolynomialImage.Annihilators (centralStage p z I) (paintedPaths p) (paintedRanks p))
    (hz : Infinitesimal (rowDiff P p) z.incl (z.character (x :: xs)))
    (h : Meets p (operators (afterIntegral p D))) :
    let L : Pairing (afterIntegral p D).V (rightStep p D).V := Pairing.reduce D.matrix.form
    let J := L.comp (project P p D).toLinearMap
    Conclusion (rowCycles p) p.cycle (operators (row_rep P p)) (rowDiff P p) I
      (TargetGroup p).native.geometry (TargetGroup p).sig.kind.mult (order p)
      (TargetGroup p).native.profile (operators (rightStep p D)) J (fullMetric P p D a u) ∧
    (afterIntegral p D).Simple ∧
    D.matrix.form.ker = differences Q.ω (inputAction p (prior P p)) ∧
    ∃ l : Action.Match (row_rep P p) (afterIntegral p D), l.f = project P p D := by
  obtain ⟨hf,hi⟩ := (point_criterion P p D).mp h
  exact painted_character P p D s a u (central_primitive p z I pr)
    (row_compatible P p) hz hf hi le_rfl le_rfl

theorem description_of_radical
    (pr : PolynomialImage.Annihilators (centralStage p z I) (paintedPaths p) (paintedRanks p))
    (hz : Infinitesimal (rowDiff P p) z.incl (z.character (x :: xs)))
    (h : Meets p (operators (afterIntegral p D))) :
    ∀ v, v ∈ differences Q.ω (inputAction p (prior P p)) ↔
      ∀ y t, D.matrix.form v (pureTensor y t) = 0 := by
  obtain ⟨hf,hi⟩ := (point_criterion P p D).mp h
  have hd := central_visible p z I P pr hz (rowKernel P p D)
  have hp := (row_pure_iff P p D hf hi hd).mp rfl
  have he := point_radical P p D hd h
  intro v
  constructor
  · intro hv y t
    rw [← he] at hv
    change D.matrix.form v = 0 at hv
    rw [hv]
    rfl
  intro hs
  by_contra hv
  obtain ⟨y,t,hn⟩ := hp v hv
  exact hn (hs y t)

end BMSZ.Theory.Paper.Howe
