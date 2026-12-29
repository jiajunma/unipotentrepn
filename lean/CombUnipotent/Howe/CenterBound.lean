import CombUnipotent.Howe.CenterStar

/-!
# The analytic and geometric conclusions at a single occupied marking

First isolate detection on the final row. A nonzero integral
realization, for instance from aligned compact phases, then
suffices. The primitive ideal statements enter only when
identifying the annihilator and proving detection.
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

open Orbit.MYD _root_.ACResult GoodOscillator

variable {ys : DualPart} (p : Paint ys) (P : Choices)
  (u : ∃ E, p.cycle = MYD.generator E)

include u in
theorem aligned_singleton (R : Choices) (a : Aligned R p)
    (d : ∀ M, Visible (X := row_rep P p) (paintCycles p) M) :
    row P p = integralRow p ∧ (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (groupAt p.kind p.sign).native.defining (operators (row_rep P p)) ∧
    HasOrder (atCover p) (row_rep P p) (order p) ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle ∧
    (paintCycles p).has (operators (integralRep p)) p.cycle :=
  singleton_integral p P u d (integral_iterates p) (aligned_integral_nonzero R p a)

variable {Z : Type} {z : centerAt (atCover p) Z}
  (h : (nativeModel (atCover p)).HarishChandra z) (t : AlongCenters p h)
  (I : Set (rowAlgebra p))
  (pr : PolynomialImage.Annihilators (centralStage p z I) (paintedPaths p) (paintedRanks p))
include t pr

theorem history_detects (M : Invariant (operators (row_rep P p))) :
    Visible (X := row_rep P p) (paintCycles p) M :=
  central_visible p z I P pr (history_character p P h t) M

theorem history_terminal {i : Index} (a : Iterates p i) (m : Meets p (operators (repAt p i))) :
    annihilator (rowDiff P p) = I ∧
    (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (groupAt p.kind p.sign).native.defining (operators (row_rep P p)) ∧
    HasOrder (atCover p) (row_rep P p) (order p) ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle ∧ row P p = i :=
  terminal_character p P a m z I pr (history_character p P h t)

include u in
theorem history_singleton {i : Index} (a : Iterates p i) (n : Nontrivial (repAt p i).V) :
    annihilator (rowDiff P p) = I ∧ row P p = i ∧
    (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (groupAt p.kind p.sign).native.defining (operators (row_rep P p)) ∧
    HasOrder (atCover p) (row_rep P p) (order p) ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle ∧
    (paintCycles p).has (operators (repAt p i)) p.cycle := by
  have w := singleton_integral p P u (history_detects p P h t I pr) a n
  exact ⟨(central_simple p z I P pr (history_character p P h t) w.2.1).1,w⟩

end BMSZ.Theory.Paper.Howe
