import CombUnipotent.Howe.StepAgreement

/-!
# Applying the integral step after a prescribed full predecessor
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

variable (P : Choices) {xs : DualPart} {x : ℕ} (p : Paint (x :: xs))

theorem prior_simple : (prior P p).Simple ↔ (row_rep P p.tail).Simple := by
  rw [prior,← p.dual]
  rfl

theorem prior_unitary : Unitarizable (prior P p) ↔ Unitarizable (row_rep P p.tail) := by
  rw [prior,← p.dual]
  rfl

theorem prior_order :
    HasOrder (cover p.kind.dual p.tail.sign) (prior P p) (order p.tail) ↔
    HasOrder (cover p.tail.kind p.tail.sign) (row_rep P p.tail) (order p.tail) := by
  rw [prior,← p.dual]
  rfl

variable (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
  (m : Measure (SourceGroup p).G) [m.IsHaarMeasure]

theorem row_exists (a : HasOrder (cover p.tail.kind p.tail.sign) (row_rep P p.tail) (order p.tail)) :
    ∃ D : StepData p Q (prior P p) m, 0 < D.c ∧ D.InputBound (order p.tail) ∧
      Overconvergent (TargetGroup p) (SourceGroup p) (inputAction p (prior P p)) D.J := by
  obtain ⟨D,hc,h⟩ := step_exists p Q m ((prior_order P p).mpr a)
  exact ⟨D,hc,h,D.over (step_range p) h⟩

theorem row_integral (a : HasOrder (cover p.tail.kind p.tail.sign) (row_rep P p.tail) (order p.tail))
    (u : Unitarizable (row_rep P p.tail)) (b : (row_rep P p.tail).Simple)
    (D : StepData p Q (prior P p) m) :
    (row_rep P p).Quotient (afterIntegral p D) ∧
    CasselmanWallach (cover p.kind p.sign) (operators (afterIntegral p D)) ∧
    Genuine (TargetGroup p).native.defining (operators (afterIntegral p D)) ∧
    Unitarizable (afterIntegral p D) ∧
    HasOrder (cover p.kind p.sign) (afterIntegral p D) (order p) ∧
    ((afterIntegral p D).Simple ↔ Nontrivial (afterIntegral p D).V) := by
  have h := (prior_order P p).mpr a
  have v := (prior_unitary P p).mpr u
  exact ⟨row_integral_quotient p D P (Action.quotient_self _),step_smooth p D,step_genuine p D,
    step_unitary p D h v,step_order p D h,step_simple p D h v (fun _ ↦ (prior_simple P p).mpr b)⟩

end BMSZ.Howe.SmoothTower
