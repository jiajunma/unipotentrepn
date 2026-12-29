import CombUnipotent.Howe.ProjectionSupport

/-!
# A support test on a single filtration of an actual quotient

The support test only uses the defining module of the quotient
and its graded action on one good filtration. It does not require
a cycle or a choice of multiplicities for that filtration.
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

variable {ys : DualPart} (p : Paint ys)

abbrev paintedRanks := Cycle.orbitRanks (groupAt p.kind p.sign).space (SquareRoot.orbit p)
abbrev paintedPaths := (groupAt p.kind p.sign).native.paths (atCover p).finite

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {t : (groupAt p.kind p.sign).G →* (X →L[ℂ] X)} {v : MarkedCycle}

theorem painted_read (h : (paintCycles p).has t v) (F : Layers (groupAt p.kind p.sign).V X)
    (g : Layers.Good (paintedPaths p) (groupAt p.kind p.sign).native.K.subtype t F) :
    (paintedRanks p).reads F.Gr (MYD.forget v) :=
  GoodPrimitive.weak (S := diagramStage p rfl) (atCover p) rfl h F g

def AllPoints (F : Layers (groupAt p.kind p.sign).V X) : Prop :=
  ∀ j : SYD.Point, 0 < MYD.forget p.cycle j →
    j ∈ (paintedRanks p).points ∧
    Moment.point ((paintedRanks p).matrix j) ∈ Module.support (Poly (groupAt p.kind p.sign).V) F.Gr

def Meets (t : (groupAt p.kind p.sign).G →* (X →L[ℂ] X)) : Prop :=
  ∃ F : Layers (groupAt p.kind p.sign).V X,
    Layers.Good (paintedPaths p) (groupAt p.kind p.sign).native.K.subtype t F ∧ AllPoints p F

theorem points_iff (h : (paintCycles p).has t v) (le : v ≤ p.cycle)
    (F : Layers (groupAt p.kind p.sign).V X)
    (g : Layers.Good (paintedPaths p) (groupAt p.kind p.sign).native.K.subtype t F) :
    AllPoints p F ↔ v = p.cycle := by
  have := g.good
  exact (support_iff (Homogeneous.paint_multiplicity p)
    ((paintCycles p).effective h) le (painted_read p h F g)).symm

theorem meets_iff (h : (paintCycles p).has t v) (le : v ≤ p.cycle) :
    Meets p t ↔ v = p.cycle := by
  constructor
  · rintro ⟨F,g,a⟩
    exact (points_iff p h le F g).mp a
  intro e
  obtain ⟨F,g,_⟩ := h.1.2.2
  exact ⟨F,g,(points_iff p h le F g).mpr e⟩

theorem quotient_points (P : Choices) {Y : Action (groupAt p.kind p.sign).G}
    (q : (row_rep P p).Quotient Y) :
    Meets p (operators Y) ↔ (paintCycles p).has (operators Y) p.cycle := by
  obtain ⟨v,h,le⟩ := quotient_upper P p q
  exact (meets_iff p h le).trans ⟨fun e ↦ e ▸ h,fun g ↦ (paintCycles p).unique h g⟩

theorem iterates_points {i : Index} (h : Iterates p i) :
    Meets p (operators (repAt p i)) ↔ (paintCycles p).has (operators (repAt p i)) p.cycle :=
  quotient_points p standard (h.quotient standard)

end BMSZ.Theory.Paper.Howe
