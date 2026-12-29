import CombUnipotent.Howe.CoreColumns
import CombUnipotent.Howe.HarishProjection

/-! # One ideal suffices for the PBW lower bound in the smooth projection -/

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

open JAMS JAMS.Family UniversalEnvelopingAlgebra
open scoped Matrix.Norms.Operator

open Orbit.MYD _root_.ACResult FamilyBounds Orbit.Levi
open BMSZ.AC Counting.Continuation BMSZ.Theory.Annihilator
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {ys : DualPart} (p : Paint ys)

abbrev signatureFamily := family (groupAt p.kind p.sign).sig.kind
abbrev signatureSize := (groupAt p.kind p.sign).sig.dim

def greatestMatrix : TwoSidedIdeal ((signatureFamily p).U (signatureSize p)) :=
  (classical_greatest (signature_classicalSize _) (paint_length p)).choose

theorem greatestMatrix_spec :
    IsGreatest {I : TwoSidedIdeal ((signatureFamily p).U (signatureSize p)) |
      Over (Neutral.values ys) I} (greatestMatrix p) :=
  (classical_greatest (signature_classicalSize _) (paint_length p)).choose_spec.1

variable (a : DefiningBasis (groupAt p.kind p.sign))

def greatestIdeal : TwoSidedIdeal (matrixEnvelope p) :=
  (greatestMatrix p).comap a.columnEnvelope

theorem greatestIdeal_spec :
    IsGreatest {I | AC.Isometry.StableOver (definingKernel p a) I} (greatestIdeal p a) :=
  a.column_greatest (signature_classicalSize _) (paint_length p) (greatestMatrix_spec p)

abbrev rowVariety (J : TwoSidedIdeal (matrixEnvelope p)) :=
  (AV.enveloping (matrixLie (groupAt p.kind p.sign).space)).variety J

theorem greatest_dimension_min (J : TwoSidedIdeal (matrixEnvelope p)) (hp : J ≠ ⊤)
    (h : definingKernel p a ⊆ J) :
    AV.DualSpace.dim (rowVariety p (greatestIdeal p a)) ≤ AV.DualSpace.dim (rowVariety p J) :=
  AC.Isometry.greatest_dimension J (a.columnKernel_stable _) (greatestIdeal_spec p a) hp h

theorem greatest_lower_iff :
    quotientLower p (definingKernel p a) ↔
      traceDimension p (stratum p) ≤ AV.DualSpace.dim (rowVariety p (greatestIdeal p a)) := by
  have h := (greatestIdeal_spec p a).1
  exact ⟨fun lo ↦ lo _ h.1 h.2.1, fun e J hp hJ ↦ e.trans (greatest_dimension_min p a J hp hJ)⟩

theorem lower_of_top
    (h : tracePoint (groupAt p.kind p.sign).space '' stratum p ⊆
      rowVariety p (greatestIdeal p a)) : quotientLower p (definingKernel p a) :=
  (greatest_lower_iff p a).mpr (AV.DualSpace.dim_mono h)

end BMSZ.Theory.Paper.Howe
