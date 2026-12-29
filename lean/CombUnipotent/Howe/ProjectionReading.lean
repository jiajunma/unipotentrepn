import CombUnipotent.Howe.ProjectionCharacter

/-! # Tests for the normalized projection and the two twisted actions -/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open BMSZ BMSZ.Theory BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower Theory.InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
open Heisenberg.TensorIdentification Orbit
open scoped Classical

theorem theta_quotient_reading (P : Choices) {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
    {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
    {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)
    {v : MarkedCycle} (hf : (rowCycles p).has (operators (row_rep P p)) v) :
    ∃ w, (rowCycles p).has (operators (afterIntegral p D)) w ∧ w ≤ v := by
  obtain ⟨a, b, ha, hb, hv⟩ :=
    (rowCycles p).exact (r := operators (afterIntegral p D)) hf
      (project P p D) (project_open P p D) (project_onto P p D)
      (project_equivariant P p D)
  refine ⟨b, hb, ?_⟩
  have ha0 : 0 ≤ a := (rowCycles p).effective ha
  rw [hv]
  exact le_add_of_nonneg_left ha0

end BMSZ.Theory.Paper.Howe
