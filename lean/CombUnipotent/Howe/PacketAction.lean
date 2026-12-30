import CombUnipotent.Howe.CoreLifts
import CombUnipotent.Theory.JAMSAdaptedExistence
import CombUnipotent.Theory.JAMSPacket

/-! # Special classical actions on the groups of the smooth tower -/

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

theorem quotient_genuine (P : Choices) (q : (row_rep P p).Quotient Y) :
    Genuine (TargetGroup p).native.defining (operators Y) := by
  obtain ⟨f,hf,hs,_⟩ := q
  intro hm g hg hn y
  obtain ⟨v,rfl⟩ := hs y
  exact (hf g v).symm.trans ((congrArg f (row_genuine P p hm g hg hn v)).trans (map_neg f v))

theorem special_of_killed (hi : Y.Simple)
    (hg : Genuine (TargetGroup p).native.defining (operators Y))
    {b : BasisAt (paintedSig p)} (hb : Adapted b)
    (hk : Killed (Neutral.values (x :: xs))
      (classicalDerived hb (X := Y) hw.toSmoothModerate)) :
    SpecialClassical (paintedSig p) (x :: xs) Y := by
  have hv : Valid p.kind p.sign.1 p.sign.2 := valid_of_parameter (GoodParameter.parameter p).valid
  refine ⟨?_, ?_, hw, hi, hg, b, _, hb, classical_derived_test hb (X := Y) hw.toSmoothModerate, hk⟩
  · rw [paintedSig,signature,dite_eq_left hv]
    exact (GoodParameter.parameter p).orbit.dualOrbit
  rw [paintedSig,signature,dite_eq_left hv]
  exact (GoodParameter.parameter p).form.dimension

variable (P : Choices)
  (lo : traceDimension p (stratum p) ≤ AV.DualSpace.dim (rowVariety p (rowIdeal p)))

include lo

theorem quotient_special (q : (row_rep P p).Quotient Y) (hi : Y.Simple) :
    SpecialClassical (paintedSig p) (x :: xs) Y := by
  obtain ⟨_,hb⟩ := adapted_exists (paintedSig p)
  exact special_of_killed p (quotient_smooth p P q) hi (quotient_genuine p P q) hb
    (quotient_killed p P hb lo q hi).1

theorem full_special (hi : (row_rep P p).Simple) :
    SpecialClassical (paintedSig p) (x :: xs) (row_rep P p) :=
  quotient_special p P lo (Action.quotient_self _) hi

theorem iterated_special {i : Index} (g : Iterates p i) (hi : (repAt p i).Simple) :
    SpecialClassical (paintedSig p) (x :: xs) (repAt p i) :=
  quotient_special p standard lo (g.quotient standard) hi

theorem terminal_special {i : Index} (g : Iterates p i) (h : Meets p (operators (repAt p i))) :
    row P p = i ∧ SpecialClassical (paintedSig p) (x :: xs) (row_rep P p) ∧
    Unitarizable (row_rep P p) ∧ HasOrder (atCover p) (row_rep P p) (order p) ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle := by
  obtain ⟨e,s,u,_,k,hc⟩ := ideal_terminal p P lo g h
  exact ⟨e,full_special p P lo s,u,k,hc⟩

end BMSZ.Theory.Paper.Howe
