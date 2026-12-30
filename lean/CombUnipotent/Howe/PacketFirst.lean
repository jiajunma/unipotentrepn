import CombUnipotent.Howe.EvenIdeal
import CombUnipotent.Howe.PacketSupport
import CombUnipotent.Howe.PacketZero

/-! # The metaplectic minimum and unconditional special membership on one row -/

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

attribute [local instance] dk_compact dk_count dk_finite dk_right dk_open

variable {x : ℕ} (p : Paint [x])

theorem metaplectic_top (k : p.kind = .M) :
    tracePoint (TargetGroup p).space '' stratum p ⊆ rowVariety p (rowIdeal p) := by
  have d : (SourceGroup p).sig.dim = 1 := by rw [source_size,k]; rfl
  let Q : SchrödingerPair (TargetGroup p) (SourceGroup p) := standard (row_pair p)
  apply top_of_cycle p (row_smooth standard p) (metaplectic_first standard p k)
  exact le_of_eq ((first_ideal p Q d).trans (line_annihilator p standard Q d).symm)

theorem metaplectic_dimension (k : p.kind = .M) :
    traceDimension p (stratum p) ≤ AV.DualSpace.dim (rowVariety p (rowIdeal p)) :=
  AV.DualSpace.dim_mono (metaplectic_top p k)

theorem first_dimension :
    traceDimension p (stratum p) ≤ AV.DualSpace.dim (rowVariety p (rowIdeal p)) := by
  by_cases k : p.kind = .M
  · exact metaplectic_dimension p k
  apply zero_dimension p
  apply zero_source_columns
  rw [source_size]
  cases e : p.kind <;> first | rfl | exact (k e).elim

theorem first_special (P : Choices) :
    SpecialClassical (paintedSig p) [x] (row_rep P p) ∧
    Unitarizable (row_rep P p) ∧ HasOrder (atCover p) (row_rep P p) (order p) ∧
    row P p = integralRow p ∧ (paintCycles p).has (operators (row_rep P p)) p.cycle := by
  obtain ⟨s,u,_,t,e,v⟩ := first_history P p
  exact ⟨full_special p P (first_dimension p) s,u,t,e,v⟩

theorem first_iterated_special {i : Index} (g : Iterates p i) :
    SpecialClassical (paintedSig p) [x] (repAt p i) ∧
    Unitarizable (repAt p i) ∧ HasOrder (atCover p) (repAt p i) (order p) ∧
    (paintCycles p).has (operators (repAt p i)) p.cycle := by
  obtain ⟨s,u,t,e,v⟩ := first_special p standard
  have a := e.trans ((integral_iff p _).mp g)
  subst i
  exact ⟨s,u,t,v⟩

end BMSZ.Theory.Paper.Howe
