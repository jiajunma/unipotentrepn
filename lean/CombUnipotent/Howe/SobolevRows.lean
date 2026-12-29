import CombUnipotent.Howe.SobolevStage

/-!
# The same smooth pair and growth bound in the tower

The order witness may use a different smooth dual. Transport it
to the actual pairing for a prescribed step. In the auxiliary
integral iteration, no nonvanishing or simplicity tests are needed.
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
open Sobolev

variable {A : ClassicalGroup} {d : A.CoverData} {X Y : Action A.G} {μ : ℝ}
  {J : Pairing X.V Y.V}

theorem smooth_pair_bound (b : Contragredient d (operators X) (operators Y) J)
    (hg : Genuine A.native.defining (operators X)) (hu : Unitarizable X)
    (h : HasOrder d X μ) :
    HasSmoothPair A X Y J ∧
      Bounded A.native.geometry A.sig.kind.mult μ A.native.profile (operators X) J := by
  obtain ⟨_,_,a,ha⟩ := h
  exact ⟨action_pair b hg hu,(a.order_iff b μ).mp ha⟩

theorem smooth_pair_exists (hg : Genuine A.native.defining (operators X)) (hu : Unitarizable X)
    (h : HasOrder d X μ) :
    ∃ (Y : Action A.G) (J : Pairing X.V Y.V),
      Contragredient d (operators X) (operators Y) J ∧ HasSmoothPair A X Y J ∧
      Bounded A.native.geometry A.sig.kind.mult μ A.native.profile (operators X) J := by
  obtain ⟨Y,J,b,hb⟩ := h
  exact ⟨Y,J,b,action_pair b hg hu,hb⟩

namespace IntegralModel

variable {S : ClassicalGroup} {Q : SchrödingerPair S A}
  {m : Measure A.G} [m.IsHaarMeasure] (D : IntegralModel Q X m)
  (r : GrowthStep S.sig A.sig μ) (h : HasOrder Q.source X μ) (u : Unitarizable X)

include r h u in
theorem smooth_output :
    HasSmoothPair S D.left D.right (Pairing.reduce D.matrix.form) ∧
      Bounded S.native.geometry S.sig.kind.mult ((A.sig.dim : ℝ) - S.sig.kind.nu S.sig.dim)
        S.native.profile (operators D.left) (Pairing.reduce D.matrix.form) :=
  smooth_pair_bound D.pairing D.genuine (D.unitary r h u) (D.hasOrder r h)

end IntegralModel

section Step
variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {X : Action (SourceGroup p).G} {m : Measure (SourceGroup p).G} [m.IsHaarMeasure]
  (D : StepData p Q X m)

theorem smooth_step_output (h : HasOrder Q.source X (order p.tail)) (u : Unitarizable X) :
    HasSmoothPair (TargetGroup p) (afterIntegral p D) (rightStep p D)
      (Pairing.reduce D.matrix.form) ∧
      Bounded (TargetGroup p).native.geometry (TargetGroup p).sig.kind.mult (order p)
        (TargetGroup p).native.profile (operators (afterIntegral p D)) (Pairing.reduce D.matrix.form) :=
  smooth_pair_bound (step_dual p D) (step_genuine p D) (step_unitary p D h u) (step_order p D h)

theorem smooth_integral_step (L : StepData p Q (integralPrior p) m) :
    HasSmoothPair (TargetGroup p) (afterIntegral p L) (rightStep p L)
      (Pairing.reduce L.matrix.form) ∧
      Bounded (TargetGroup p).native.geometry (TargetGroup p).sig.kind.mult (order p)
        (TargetGroup p).native.profile (operators (afterIntegral p L)) (Pairing.reduce L.matrix.form) :=
  smooth_step_output p L (integral_prior_bound p)
    ((source_unitary p).mpr (integral_iterates p.tail).unitary)

end Step

variable {xs : DualPart} {x : ℕ} (P : Choices)

theorem integral_pair (p : Paint xs) :
    ∃ (Y : Action (groupAt p.kind p.sign).G) (J : Pairing (integralRep p).V Y.V),
      Contragredient (cover p.kind p.sign) (operators (integralRep p)) (operators Y) J ∧
      HasSmoothPair (groupAt p.kind p.sign) (integralRep p) Y J ∧
      Bounded (groupAt p.kind p.sign).native.geometry (groupAt p.kind p.sign).sig.kind.mult
        (order p) (groupAt p.kind p.sign).native.profile (operators (integralRep p)) J :=
  smooth_pair_exists (integral_iterates p).genuine (integral_iterates p).unitary
    (integral_iterates p).bound

theorem row_pair_of_tests (p : Paint xs) (h : Passes p) :
    ∃ (Y : Action (groupAt p.kind p.sign).G) (J : Pairing (row_rep P p).V Y.V),
      Contragredient (cover p.kind p.sign) (operators (row_rep P p)) (operators Y) J ∧
      HasSmoothPair (groupAt p.kind p.sign) (row_rep P p) Y J ∧
      Bounded (groupAt p.kind p.sign).native.geometry (groupAt p.kind p.sign).sig.kind.mult
        (order p) (groupAt p.kind p.sign).native.profile (operators (row_rep P p)) J := by
  obtain ⟨_,u,g,b⟩ := passes_analytic P p h
  exact smooth_pair_exists g u b

theorem one_row_pair (p : Paint [x]) :
    ∃ (Y : Action (TargetGroup p).G) (J : Pairing (row_rep P p).V Y.V),
      Contragredient (cover p.kind p.sign) (operators (row_rep P p)) (operators Y) J ∧
      HasSmoothPair (TargetGroup p) (row_rep P p) Y J ∧
      Bounded (TargetGroup p).native.geometry (TargetGroup p).sig.kind.mult
        (rowOrder p) (TargetGroup p).native.profile (operators (row_rep P p)) J := by
  obtain ⟨_,u,g,b⟩ := one_row P p
  exact smooth_pair_exists g u b

end BMSZ.Howe.SmoothTower
