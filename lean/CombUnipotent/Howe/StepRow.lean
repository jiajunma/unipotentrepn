import CombUnipotent.Howe.StepTwist

/-!
# The analytic conclusions on the same twisted integral quotient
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

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {X : Action (SourceGroup p).G} {m : Measure (SourceGroup p).G} [m.IsHaarMeasure]
  (D : StepData p Q X m)

theorem step_smooth :
    CasselmanWallach Q.target (operators (afterIntegral p D)) :=
  twist_cw (post p) D.smooth

theorem step_genuine :
    Genuine (TargetGroup p).native.defining (operators (afterIntegral p D)) :=
  twist_genuine (post p) (op_kernel _ _ _) D.genuine

theorem step_order (h : HasOrder Q.source X (order p.tail)) :
    HasOrder Q.target (afterIntegral p D) (order p) :=
  (D.hasOrder (step_range p) (h.twist (pre p))).twist (post p)

theorem step_unitary (h : HasOrder Q.source X (order p.tail)) (u : Unitarizable X) :
    Unitarizable (afterIntegral p D) :=
  unitary_twist (post p) (D.unitary (step_range p) (h.twist (pre p)) (unitary_twist (pre p) u))

theorem step_simple (h : HasOrder Q.source X (order p.tail)) (u : Unitarizable X)
    (s : Nontrivial X.V → X.Simple) :
    (afterIntegral p D).Simple ↔ Nontrivial (afterIntegral p D).V :=
  (simple_twist (post p)).trans (D.simple_iff (step_range p)
    (h.twist (pre p)) (unitary_twist (pre p) u) (fun n ↦ (simple_twist (pre p)).mpr (s n)))

theorem step_quotient [PolynormableSpace ℂ X.V] :
    (calculation p Q X).Quotient (afterIntegral p D) := by
  have : PolynormableSpace ℂ (beforeAction p X).V := ‹PolynormableSpace ℂ X.V›
  exact quotient_twist (post p) D.quotient

theorem row_integral_quotient (P : Choices) (q : (prior P p).Quotient X) :
    (row_rep P p).Quotient (afterIntegral p D) := by
  have : PolynormableSpace ℂ X.V := D.paired.left.poly
  exact quotient_comp (row_quotient p Q P q) (step_quotient p D)

end BMSZ.Howe.SmoothTower
