import CombUnipotent.Howe.ProjectionChange

/-!
# The actual orbit, dimension and both signs of the geometric lift

Evaluate the corrected descent program at the two painted real
forms. The first bound will use the source sign here. Only after
that bound is known do we apply the target sign.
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
variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))

abbrev rowProgram (h : 2 ≤ (TargetGroup p).sig.dim) :=
  p.program (diagram_realizes p rfl) (diagram_realizes p.tail p.dual) h

variable (h : 2 ≤ (TargetGroup p).sig.dim)
include h

theorem row_program_orbit : (rowProgram p h).orbit = SquareRoot.orbit p :=
  SquareRoot.orbit_target (diagram_realizes p rfl) (diagram_realizes p.tail p.dual) h

theorem row_descent :
    DualPart.momentDescent (SquareRoot.orbit p) (finrank ℂ (SourceGroup p).V) =
      SquareRoot.orbit p.tail := by
  rw [← row_program_orbit p h]
  exact SquareRoot.orbit_source (diagram_realizes p rfl) (diagram_realizes p.tail p.dual) h

theorem row_partition :
    Partition (Orbit.orthogonal (TargetGroup p).sig.kind) (SquareRoot.orbit p) := by
  rw [← row_program_orbit p h]
  exact (rowProgram p h).setup.part

theorem row_regular :
    DualPart.RegularDescent (SquareRoot.orbit p) (finrank ℂ (SourceGroup p).V) := by
  have he : finrank ℂ (SourceGroup p).V = (SourceGroup p).sig.dim :=
    (diagramStage p.tail p.dual).dimension_eq
  rw [← row_program_orbit p h,he]
  exact (rowProgram p h).setup.good.1

theorem row_size :
    (SquareRoot.orbit p).sum = finrank ℂ (TargetGroup p).V := by
  rw [← row_program_orbit p h]
  exact (rowProgram p h).dim.symm.trans (diagramStage p rfl).dimension_eq.symm

omit h in
def rawCycle : MarkedCycle :=
  MYD.formula (TargetGroup p).sig.kind (SquareRoot.orbit p)
    ((SourceGroup p).sig.p,(SourceGroup p).sig.q)
    ((TargetGroup p).sig.p,(TargetGroup p).sig.q) (inputMap p.before p.tail.cycle)

theorem raw_formula : outputMap p.after (rawCycle p) = p.cycle := by
  have ht := p.twists (diagram_realizes p rfl) (diagram_realizes p.tail p.dual) h
  have e := (rowProgram p h).formula_eq
  rw [row_program_orbit,ht.1,ht.2] at e
  rw [rawCycle,input_eq]
  exact e

end BMSZ.Theory.Paper.Howe
