import CombUnipotent.Howe.PaintedEntry
import CombUnipotent.Howe.ProjectionUpper
import CombUnipotent.Howe.IterateProperties

/-!
# The preceding integral row as a source for the selected doubling problem

There is no nonvanishing or simplicity hypothesis in either the
growth estimate or the identification of the source.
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
open RallisRange FamilyBounds

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  (h : 2 ≤ (TargetGroup p).sig.dim) {i : Index}

theorem preceding_genuine (t : Iterates p.tail i) :
    Genuine (SourceGroup p).native.defining (operators (sourceAt p i)) := by
  change Genuine (groupAt p.kind.dual p.tail.sign).native.defining (operators (sourceAt p i))
  rw [sourceAt,← p.dual]
  exact t.genuine

theorem preceding_cycle :
    (diagramCycles p.tail p.kind.dual).has (operators (sourceAt p i)) p.tail.cycle ↔
      (paintCycles p.tail).has (operators (repAt p.tail i)) p.tail.cycle := by
  rw [sourceAt,← p.dual]

theorem preceding_orbit
    (u : (paintCycles p.tail).has (operators (repAt p.tail i)) p.tail.cycle) :
    onOrbit (cover p.kind.dual p.tail.sign)
      (DualPart.momentDescent (rowProgram p h).orbit (SourceGroup p).sig.dim)
      (operators (sourceAt p i)) p.tail.cycle := by
  have e : finrank ℂ (SourceGroup p).V = (SourceGroup p).sig.dim :=
    (diagramStage p.tail p.dual).dimension_eq
  rw [row_program_orbit,← e,row_descent p h]
  exact ((preceding_cycle p).mpr u).2

theorem selected_margin :
    -(kappa (TargetGroup p).sig.kind (rowProgram p h).orbit.sum
      (SourceGroup p).sig.dim : ℝ) - 1 < order p.tail := by
  have e := (RallisRange.split (rowProgram p h).setup (rowCase p h)).kappa
  change (TargetGroup p).sig.kind.p₀ (TargetGroup p).sig.dim (SourceGroup p).sig.dim =
    (kappa (TargetGroup p).sig.kind (rowProgram p h).orbit.sum (SourceGroup p).sig.dim : ℝ) at e
  rw [← e]
  exact (step_range p).margins.2.2.2.2

end BMSZ.Theory.Paper.Howe
