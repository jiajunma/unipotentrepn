import CombUnipotent.Howe.CenterStandard
import CombUnipotent.Howe.CenterQuotient

/-!
# Single-group inputs for every smooth history

The charts are fixed per admissible signature. They need not be
related for different signatures. At the final group one may even
specify another standard chart.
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

open GoodOscillator BMSZ.Howe.CenterTransfer BMSZ.Howe.JointTest

def StandardCharts : Prop :=
  ∀ s v, GoodParameter.Parameter.Valid s v →
    ∃ (Z : Type) (z : centerAt (cover s v) Z)
      (h : (nativeModel (cover s v)).HarishChandra z), StandardCenter h

variable (a : StandardCharts) {ys : DualPart} (p : Paint ys)
  {Z : Type} {z : centerAt (atCover p) Z}
  {c : (nativeModel (atCover p)).HarishChandra z} (hc : StandardCenter c)

include a hc

theorem standard_history : AlongCenters p c := by
  induction ys generalizing Z with
  | nil => exact True.intro
  | cons x xs ih =>
    obtain ⟨V,v,h,hv⟩ := a p.tail.kind p.tail.sign (GoodParameter.parameter p.tail).valid
    exact hc.step hv (ih p.tail hv)

variable (P : Choices)

theorem standard_character :
    Infinitesimal (rowDiff P p) z.incl (z.character ys) :=
  history_character p P c (standard_history a p hc)

theorem standard_quotient_character {Y : Action (groupAt p.kind p.sign).G}
    (q : (row_rep P p).Quotient Y) :
    Infinitesimal (actionDiff (atCover p) (quotient_smooth p P q)) z.incl (z.character ys) :=
  quotient_character p P q c (standard_history a p hc)

theorem standard_iterated_character {i : Index} (g : Iterates p i) :
    Infinitesimal (actionDiff (atCover p) g.smooth) z.incl (z.character ys) :=
  iterated_character p c (standard_history a p hc) g

end BMSZ.Theory.Paper.Howe
