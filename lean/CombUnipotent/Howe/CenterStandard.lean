import CombUnipotent.Howe.CenterAtStage
import CombUnipotent.Howe.CenterSeries

/-!
# Standard full centers on the native covers

Use the isometries of one group as the extra automorphisms.
This specifies the invariant center before choosing a second group.
For a given model use its normalized coordinates and its actual
complex isometry action.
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

variable {Z : Type} {ys : DualPart} {p : Paint ys} {s : Kind} (e : p.kind = s)
  {y : centerAt (atCover p) Z} {b : (nativeModel (atCover p)).HarishChandra y}

theorem StandardCenter.change (a : StandardCenter b) :
    StandardCenter (harishOn p e b) := by
  subst s
  exact a

variable {x : ℕ} {q : Paint (x :: ys)}
    {Y : Type} {w : centerAt (atCover q) Y}
    {f : (nativeModel (atCover q)).HarishChandra w}

theorem StandardCenter.step (a : StandardCenter f)
    {v : centerAt (atCover q.tail) Z}
    {g : (nativeModel (atCover q.tail)).HarishChandra v}
    (h : StandardCenter g) (ht : AlongCenters q.tail g) : AlongCenters q f := by
  let Q := pair (row_pair q)
  have u := h.change q.dual
  rw [AlongCenters]
  refine ⟨Z,v,g,Q,ht,?_,?_⟩
  · exact BMSZ.Howe.JointTest.actual_tests f (harishOn _ q.dual g) Q
      (row_delete q).rank a.chart u.chart
  exact (actual_lifts (nativeModel (atCover q)) (nativeModel (beforeCover q)) Q
    a.indices u.indices).1

end BMSZ.Theory.Paper.Howe
