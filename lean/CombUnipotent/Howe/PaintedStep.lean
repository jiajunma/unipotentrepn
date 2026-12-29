import CombUnipotent.Howe.ActionReading
import CombUnipotent.Howe.PaintedSource
import CombUnipotent.Howe.IterateUnique

/-!
# From the signed parabolic comparison to a chosen actual integral

The only new cycle computation in each step concerns the induced
sections. The previous reading is the induction hypothesis.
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

open Orbit.MYD _root_.ACResult Module
open RallisRange FamilyBounds

/-- Keep the integral witnessing the family entry, including the
opposite character on the contragredient. -/
theorem entry_integral {S A : ClassicalGroup} (Q : SchrödingerPair S A)
    (C : Associated.{0} S.G) (χ : UnitaryCharacter A.G) (v : MarkedCycle)
    {X Y : Action A.G} {J : Pairing X.V Y.V}
    (d : A.CoverData) (b : Contragredient d (operators X) (operators Y) J) :
    letI := b.left.poly
    letI := b.left.count
    let E : Entry A := ⟨S,C,Q.dim,Q.ω,χ⟩
    E.Realized (operators X) J ⟨v,v,v⟩ →
      ∃ D : IntegralModel Q (GoodTower.twist χ.val X) A.dg, C.has (operators D.left) v := by
  intro E
  rintro ⟨r,t,c,I,_,hi⟩
  exact ⟨⟨GoodTower.twist χ.inverse.val Y,J,b.twist χ,r,t,c,I⟩,hi⟩

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  (h : 2 ≤ (TargetGroup p).sig.dim) {i : Index}
  {Y : Action (SourceGroup p).G} {J : Pairing (sourceAt p i).V Y.V}
  (b : Contragredient (cover p.kind.dual p.tail.sign) (operators (sourceAt p i)) (operators Y) J)
  (hb : Bounded (SourceGroup p).native.geometry (SourceGroup p).sig.kind.mult
    (order p.tail) (SourceGroup p).native.profile (operators (sourceAt p i)) J)
  (t : Iterates p.tail i)
  (u : (paintCycles p.tail).has (operators (repAt p.tail i)) p.tail.cycle)

include t u hb

theorem painted_ranks (w : actionInduction (rowRows p h) b) :
    actionRanks (rowRows p h) b p.tail.cycle :=
  action_ranks_of_real _ b (preceding_genuine p t) ((source_unitary p).mpr t.unitary)
    hb (selected_margin p h) (rowProgram p h).member (preceding_orbit p h u) w

theorem painted_entry (w : actionEstimate (rowRows p h) b p.tail.cycle) :
    letI := b.left.poly
    letI := b.left.count
    let E : Entry (SourceGroup p) :=
      ⟨TargetGroup p,diagramCycles p p.kind,(rowOscillator p h).dim,
        (rowOscillator p h).ω,pre p⟩
    E.Realized (operators (sourceAt p i)) J ⟨rawCycle p,rawCycle p,rawCycle p⟩ := by
  have H := action_reading (rowRows p h) b (preceding_genuine p t)
    ((source_unitary p).mpr t.unitary) hb (selected_margin p h)
    (preceding_orbit p h u) w (rowCase p h)
  rw [case_entry p h] at H
  rw [← case_formula p h]
  exact H

theorem painted_integral (w : actionEstimate (rowRows p h) b p.tail.cycle) :
    ∃ D : StepData p (rowOscillator p h) (sourceAt p i) (SourceGroup p).dg,
      (paintCycles p).has (operators (afterIntegral p D)) p.cycle := by
  obtain ⟨D,hi'⟩ := entry_integral (rowOscillator p h) (paintCycles p)
    (pre p) (rawCycle p) (cover p.kind.dual p.tail.sign) b (painted_entry p h b hb t u w)
  refine ⟨D,?_⟩
  rw [← raw_formula p h]
  exact output_characters p hi'

theorem painted_step (w : actionEstimate (rowRows p h) b p.tail.cycle)
    {k : Index} (hk : Iterates p k) :
    (paintCycles p).has (operators (repAt p k)) p.cycle := by
  obtain ⟨D,hD⟩ := painted_integral p h b hb t u w
  rw [hk.unique (t.extend D)]
  exact match_reading (paintCycles p) (chosenStep p D) hD

end BMSZ.Theory.Paper.Howe
