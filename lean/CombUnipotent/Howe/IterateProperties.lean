import CombUnipotent.Howe.IterateSource

/-!
# Properties of every iterated integral quotient

The sharp estimate is available at the next step even if a previous
quotient vanished. No nonvanishing assumption enters the induction.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

namespace Iterates

variable {xs : DualPart} {p : Paint xs} {i : Index} (h : Iterates p i)
include h

theorem genuine :
    Genuine (groupAt p.kind p.sign).native.defining (operators (repAt p i)) := by
  cases xs with
  | nil =>
    rw [(iterates_start _ _).mp h]
    exact seed_genuine standard p
  | cons y ys =>
    obtain ⟨_,_,_,_,_,D,rfl⟩ := (iterates_step _ _).mp h
    exact genuine_match (chosenStep p D) (step_genuine p D)

theorem bound : HasOrder (cover p.kind p.sign) (repAt p i) (order p) := by
  induction xs generalizing i with
  | nil =>
    rw [(iterates_start _ _).mp h]
    exact initial_order standard p _
  | cons y ys ih =>
    obtain ⟨_,hj,_,_,_,D,rfl⟩ := (iterates_step _ _).mp h
    exact chosenStep_order p D (ih hj)

theorem unitary : Unitarizable (repAt p i) := by
  induction xs generalizing i with
  | nil =>
    rw [(iterates_start _ _).mp h]
    exact seed_unitary standard p
  | cons y ys ih =>
    obtain ⟨_,hj,_,_,_,D,rfl⟩ := (iterates_step _ _).mp h
    exact (unitary_match (chosenStep p D)).mp
      (step_unitary p D ((source_order p).mpr hj.bound) ((source_unitary p).mpr (ih hj)))

theorem simple_iff : (repAt p i).Simple ↔ Nontrivial (repAt p i).V := by
  induction xs generalizing i with
  | nil =>
    rw [(iterates_start _ _).mp h]
    exact ⟨fun s ↦ s.1,fun _ ↦ (seed_simple standard p).2⟩
  | cons y ys ih =>
    obtain ⟨_,hj,_,_,_,D,rfl⟩ := (iterates_step _ _).mp h
    have s := step_simple p D ((source_order p).mpr hj.bound)
      ((source_unitary p).mpr hj.unitary) (fun n ↦
        (source_simple p).mpr ((ih hj).mpr ((source_nonzero p).mp n)))
    exact (simple_match (chosenStep p D)).symm.trans (s.trans (nontrivial_match (chosenStep p D)))

theorem quotient (P : Choices) : (row_rep P p).Quotient (repAt p i) := by
  induction xs generalizing i with
  | nil =>
    rw [(iterates_start _ _).mp h]
    exact Action.quotient_self _
  | cons y ys ih =>
    obtain ⟨_,hj,_,_,_,D,rfl⟩ := (iterates_step _ _).mp h
    exact quotient_after (row_integral_quotient p D P ((source_quotient p P).mpr (ih hj)))
      (chosenStep p D)

end Iterates

end BMSZ.Howe.SmoothTower
