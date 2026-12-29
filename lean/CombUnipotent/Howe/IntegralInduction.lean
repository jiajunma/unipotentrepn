import CombUnipotent.Howe.PaintedStep
import CombUnipotent.Howe.ProjectionFirstCycle
import CombUnipotent.Howe.RecordedTiny

/-!
# The signed induction calculation needed along one history

There are no induction hypotheses on a full smooth lift. In each
step the exponent, the contragredient and the source reading are
those of the preceding integral representation. The initial line
and every one-row history are treated separately.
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
variable {x y : ℕ} {xs : DualPart}

/-- Restrict a parabolic statement to the needed source at each deletion. -/
def alongIntegral (H : ∀ {a : ℕ} {l : DualPart} (p : Paint (a :: l)),
    2 ≤ (TargetGroup p).sig.dim → ∀ {i : Index} {Y : Action (SourceGroup p).G}
      {J : Pairing (sourceAt p i).V Y.V},
      Contragredient (cover p.kind.dual p.tail.sign) (operators (sourceAt p i))
        (operators Y) J → Prop) :
    {l : DualPart} → Paint l → Prop
  | [],_ => True
  | [_],_ => True
  | _ :: _ :: _,p => alongIntegral H p.tail ∧
    ∀ (h : 2 ≤ (TargetGroup p).sig.dim) (i : Index), Iterates p.tail i →
      (paintCycles p.tail).has (operators (repAt p.tail i)) p.tail.cycle →
    ∀ (Y : Action (SourceGroup p).G) (J : Pairing (sourceAt p i).V Y.V)
      (b : Contragredient (cover p.kind.dual p.tail.sign) (operators (sourceAt p i))
        (operators Y) J),
      Bounded (SourceGroup p).native.geometry (SourceGroup p).sig.kind.mult
        (order p.tail) (SourceGroup p).native.profile (operators (sourceAt p i)) J →
      H p h b

/-- The direct weak induction formula applied just to the normalized sections. -/
def SignedInduction (p : Paint xs) : Prop :=
  alongIntegral (fun {_ _} q h {_ _ _} b ↦ actionRanks (rowRows q h) b q.tail.cycle) p

/-- A single positive weighted inequality on the actual induced sections at each step. -/
def WeightedInduction (p : Paint xs) : Prop :=
  alongIntegral (fun {_ _} q h {_ _ _} b ↦ actionEstimate (rowRows q h) b q.tail.cycle) p

/-- The comparison via real cycles on one normalized chart per character. -/
def RealComparisons (p : Paint xs) : Prop :=
  alongIntegral (fun {_ _} q h {_ _ _} b ↦ actionInduction (rowRows q h) b) p

theorem signed_of_real {p : Paint xs} (r : RealComparisons p) : SignedInduction p := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      rw [RealComparisons,alongIntegral] at r
      refine ⟨ih r.1,?_⟩
      intro h i t u Y J b hb
      exact painted_ranks p h b hb t u (r.2 h i t u Y J b hb)

theorem weighted_of_signed {p : Paint xs} (r : SignedInduction p) : WeightedInduction p := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      rw [SignedInduction,alongIntegral] at r
      refine ⟨ih r.1,?_⟩
      intro h i t u Y J b hb
      exact action_estimate_of_ranks _ b (r.2 h i t u Y J b hb)

theorem second_size (p : Paint (x :: y :: xs)) : 2 ≤ (TargetGroup p).sig.dim := by
  by_contra! hl
  have e := tiny_tail p (tiny_target p (by omega)).1
  cases e

theorem integral_cycle_of_weight {p : Paint xs} (r : WeightedInduction p)
    {i : Index} (hi : Iterates p i) :
    (paintCycles p).has (operators (repAt p i)) p.cycle := by
  induction xs generalizing i with
  | nil => exact assigned_of_passes p standard trivial (seed_cycle standard p) hi
  | cons x xs ih =>
    cases xs with
    | nil => exact first_integral_cycle p hi
    | cons y ys =>
      rw [WeightedInduction,alongIntegral] at r
      obtain ⟨j,t,_⟩ := (iterates_step p i).mp hi
      have u := ih r.1 t
      obtain ⟨Y,J,b,hb⟩ := (source_order p).mpr t.bound
      have h := second_size p
      exact painted_step p h b hb t u (r.2 h j t u Y J b hb) hi

theorem integral_cycle_of_induction {p : Paint xs} (r : SignedInduction p)
    {i : Index} (hi : Iterates p i) :
    (paintCycles p).has (operators (repAt p i)) p.cycle :=
  integral_cycle_of_weight (weighted_of_signed r) hi

end BMSZ.Theory.Paper.Howe
