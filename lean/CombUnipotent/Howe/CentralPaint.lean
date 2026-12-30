import CombUnipotent.Howe.CentralVerma
import CombUnipotent.Howe.CoreGreatest

/-! # The stable trace test on a painted smooth row -/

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
open CentralTrace

abbrev paintChar : TypeAPacket.Character ((signatureFamily p).U (signatureSize p)) :=
  classicalChar _ _ (Neutral.values ys)

theorem greatestMatrix_radical : greatestMatrix p = stablePart (radical (paintChar p)) :=
  (greatestMatrix_spec p).unique (classical_radical (signature_classicalSize _) (paint_length p))

variable (a : DefiningBasis (groupAt p.kind p.sign))

def paintTrace : matrixEnvelope p →ₗ[ℂ] ℂ :=
  (normalized (paintChar p)).comp a.columnEnvelope.toLinearMap

theorem paintTrace_one : paintTrace p a 1 = 1 := by
  change normalized (paintChar p) (a.columnEnvelope 1) = _
  rw [map_one,trace_one]

theorem paintTrace_vanishes (u : matrixEnvelope p) (hu : u ∈ greatestIdeal p a) :
    paintTrace p a u = 0 :=
  classical_trace_vanishes (signature_classicalSize _) (paint_length p) _
    (greatestMatrix_spec p).1 (a.columnEnvelope u) ((TwoSidedIdeal.mem_comap a.columnEnvelope).mp hu)

theorem paintTrace_test (u : matrixEnvelope p) :
    u ∈ greatestIdeal p a ↔ ∀ g : (groupAt p.kind p.sign).space.isometryGroup,
      ∀ v : matrixEnvelope p, paintTrace p a (v * AC.Isometry.twist g u) = 0 := by
  rw [greatestIdeal,greatestMatrix_radical,← a.column_core,AC.Isometry.mem_core]
  apply forall_congr'
  intro g
  rw [TwoSidedIdeal.mem_comap,mem_radical]
  constructor
  · intro h v
    change normalized (paintChar p) (a.columnEnvelope (v * AC.Isometry.twist g u)) = 0
    rw [map_mul]
    exact h _
  · intro h v
    obtain ⟨v,rfl⟩ := a.columnEnvelope.surjective v
    rw [← map_mul]
    exact h v

end BMSZ.Theory.Paper.Howe
