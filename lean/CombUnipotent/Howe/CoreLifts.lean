import CombUnipotent.Howe.CoreLemma
import CombUnipotent.Howe.CoreProjection

/-! # The ideal of (2.1) on smooth lifts, simple quotients and integral iterates -/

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
variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Y : Action (groupAt p.kind p.sign).G}
  (hw : CasselmanWallach (atCover p) (operators Y))

variable (P : Choices) {b : BasisAt (paintedSig p)} (hb : Adapted b)
  (lo : traceDimension p (stratum p) ≤ AV.DualSpace.dim (rowVariety p (rowIdeal p)))

include lo

theorem full_killed (hi : (row_rep P p).Simple) :
    Killed (Neutral.values (x :: xs))
      (classicalDerived hb (X := row_rep P p) (row_smooth P p).toSmoothModerate) ∧
    ∃ v, (paintCycles p).has (operators (row_rep P p)) v ∧ v ≠ 0 ∧ v ≤ p.cycle := by
  obtain ⟨v,h,e⟩ := full_upper P p
  obtain ⟨hk,hv⟩ := lemma_10_8_of_dimension p (row_smooth P p) h hb lo hi
    (native_paper_character p P hb)
  exact ⟨hk,v,h,hv,e⟩

theorem quotient_killed (q : (row_rep P p).Quotient Y) (hi : Y.Simple) :
    Killed (Neutral.values (x :: xs))
      (classicalDerived hb (X := Y) (quotient_smooth p P q).toSmoothModerate) ∧
    ∃ v, (paintCycles p).has (operators Y) v ∧ v ≠ 0 ∧ v ≤ p.cycle := by
  obtain ⟨v,h,e⟩ := quotient_upper P p q
  obtain ⟨hk,hv⟩ := lemma_10_8_of_dimension p (quotient_smooth p P q) h hb lo hi
    (native_quotient_paper p P hb q)
  exact ⟨hk,v,h,hv,e⟩

theorem iterated_killed {i : Index} (g : Iterates p i) (hi : (repAt p i).Simple) :
    Killed (Neutral.values (x :: xs))
      (classicalDerived hb (X := repAt p i) g.smooth.toSmoothModerate) ∧
    ∃ v, (paintCycles p).has (operators (repAt p i)) v ∧ v ≠ 0 ∧ v ≤ p.cycle :=
  quotient_killed p standard hb lo (g.quotient standard) hi

theorem terminal_killed {i : Index} (g : Iterates p i) (h : Meets p (operators (repAt p i))) :
    row P p = i ∧ (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (TargetGroup p).native.defining (operators (row_rep P p)) ∧
    HasOrder (atCover p) (row_rep P p) (order p) ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle ∧
    Killed (Neutral.values (x :: xs))
      (classicalDerived hb (X := row_rep P p) (row_smooth P p).toSmoothModerate) := by
  obtain ⟨e,s,u,t,k,hc⟩ := ideal_terminal p P lo g h
  exact ⟨e,s,u,t,k,hc,(full_killed p P hb lo s).1⟩

end BMSZ.Theory.Paper.Howe
