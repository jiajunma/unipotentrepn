import CombUnipotent.Howe.ProjectionUpper
import CombUnipotent.Theory.GoodFibreOrigin

/-!
# The geometric initial cycle on the smooth tower

The character line has its usual actions on the complex numbers
and the standard differential. Its stabilizer reading uses the
origin filtration, including the negative odd orthogonal line.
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

open Theory.GoodOscillator

variable {ys : DualPart} (p : Paint ys) (χ : UnitaryCharacter (groupAt p.kind p.sign).G)

def diagramAction (Y : Action (groupAt p.kind p.sign).G)
    (a : CasselmanWallach (atCover p) (operators Y)) : Smooth (diagramStage p rfl) := by
  have := a.poly
  have := Moment.separating (X := Y.V)
  let w := a.toSmoothModerate.weakAction
  let r := GoodOscillator.standard (atCover p)
  have h := r.compatible w (GoodDirections.Generators.add _ (generators _))
  exact {
    E := Y.V
    poly := a.poly
    count := a.count
    sep := a.separated
    π := operators Y
    strong := a.strong
    d := r.action w
    compat := h }

abbrev originModel := diagramAction p (GLUnitary.line χ.val) (line_cw (atCover p) χ)

def originLine : InductionStep.Line (originModel p χ) where
  coord := ContinuousLinearEquiv.refl ℂ ℂ
  character := χ
  equivariant _ _ := rfl

theorem origin_read (hd : (groupAt p.kind p.sign).sig.dim ≤ 1)
    (hc : InitialCharacter (S := groupAt p.kind p.sign) χ) :
    (paintCycles p).has (operators (GLUnitary.line χ.val)) p.cycle := by
  have a := diagram_realizes p rfl
  have b : (originLine p χ).Correct := (origin_stage (originLine p χ)).mp hc
  have h := GoodFibre.computed (atCover p) hd a rfl (originLine p χ) b
  rw [← a.small hd] at h
  exact h

theorem seed_cycle (P : Choices) (q : Paint []) :
    (paintCycles q).has (operators (row_rep P q)) q.cycle := by
  have hd : (groupAt q.kind q.sign).sig.dim ≤ 1 := by
    rw [empty_dimension]
    split <;> decide
  exact match_reading (paintCycles q) (chosen P (line_cw (atCover q) (first q)))
    (origin_read q (first q) hd (origin_correct _ _))

end BMSZ.Theory.Paper.Howe
