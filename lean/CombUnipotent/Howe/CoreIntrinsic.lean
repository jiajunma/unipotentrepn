import CombUnipotent.Howe.CoreBasis
import CombUnipotent.Howe.CoreGreatest

/-! # The canonical stable ideal and its PBW variety on each painted group -/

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
  (a b : DefiningBasis (groupAt p.kind p.sign))

theorem definingKernel_eq : definingKernel p a = definingKernel p b :=
  a.columnKernel_eq b (Neutral.values ys)

theorem greatestIdeal_eq : greatestIdeal p a = greatestIdeal p b := by
  have h := greatestIdeal_spec p a
  rw [definingKernel_eq p a b] at h
  exact h.unique (greatestIdeal_spec p b)

def rowBasis : DefiningBasis (groupAt p.kind p.sign) :=
  (standard_basis (paintedSig p)).some

def rowIdeal := greatestIdeal p (rowBasis p)

theorem rowIdeal_spec :
    IsGreatest {I | AC.Isometry.StableOver (definingKernel p a) I} (rowIdeal p) := by
  rw [rowIdeal,greatestIdeal_eq p _ a]
  exact greatestIdeal_spec p a

theorem rowIdeal_minimum :
    IsLeast {d | ∃ J : TwoSidedIdeal (matrixEnvelope p), J ≠ ⊤ ∧ definingKernel p a ⊆ J ∧
      AV.DualSpace.dim (rowVariety p J) = d} (AV.DualSpace.dim (rowVariety p (rowIdeal p))) := by
  have h := (rowIdeal_spec p a).1
  refine ⟨⟨_,h.1,h.2.1,rfl⟩,?_⟩
  rintro _ ⟨J,hJ,hk,rfl⟩
  rw [rowIdeal,greatestIdeal_eq p _ a]
  exact greatest_dimension_min p a J hJ hk

theorem rowIdeal_lower :
    quotientLower p (definingKernel p a) ↔
      traceDimension p (stratum p) ≤ AV.DualSpace.dim (rowVariety p (rowIdeal p)) := by
  rw [greatest_lower_iff,rowIdeal,greatestIdeal_eq p a (rowBasis p)]

end BMSZ.Theory.Paper.Howe
