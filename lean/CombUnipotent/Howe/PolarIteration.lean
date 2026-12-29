import CombUnipotent.Howe.PolarTest

/-!
# Positive polar coefficients throughout the integral tower

Duality and normalization of the oscillator determine the compact phases
independently of the realization. At a successor any smooth representative
of the preceding label and any Haar measure give the same phase.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical InnerProductSpace
open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Analysis.Sharp
open scoped ComplexConjugate


variable (P R : Choices) {xs : DualPart} {x : ℕ}

theorem rowPhase_independent (p : Paint xs) : rowPhase P p = rowPhase R p := by
  cases xs <;> rfl

theorem inputPhase_independent (p : Paint (x :: xs)) : inputPhase P p = inputPhase R p := by
  funext k
  unfold inputPhase priorPhase
  rw [rowPhase_independent P R]

theorem aligned_independent (p : Paint xs) : Aligned P p ↔ Aligned R p := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    rw [Aligned,Aligned,ih p.tail,inputPhase_independent P R]
    rfl

theorem polar_start (p : Paint []) :
    HasPolar (cover p.kind p.sign) (integralRep p) (rowPhase P p) := by
  rw [integralRep,integral_start]
  exact (line_polar (cover p.kind p.sign) (first p)).transport
    (chosen standard (line_cw (cover p.kind p.sign) (first p)))

variable (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {X : Theory.Action (SourceGroup p).G} {m : Measure (SourceGroup p).G} [m.IsHaarMeasure]

theorem polar_prior_rep (r : integralRow p.tail = tag p.kind.dual p.tail.sign (label X))
    (h : HasPolar (cover p.tail.kind p.tail.sign) (integralRep p.tail) (rowPhase P p.tail)) :
    HasPolar Q.source (beforeAction p X) (inputPhase P p) := by
  have e := (tag_injective p.kind.dual p.tail.sign) ((integral_prior_label p).symm.trans r)
  obtain ⟨a⟩ := (label_iff (integral_prior_smooth p)).mp e
  exact ((prior_polar P p h).transport a).twist (pre p)

theorem polar_step (D : StepData p Q X m)
    (r : integralRow p.tail = tag p.kind.dual p.tail.sign (label X))
    (h : HasPolar (cover p.tail.kind p.tail.sign) (integralRep p.tail) (rowPhase P p.tail))
    (hm : MatchesVacuum (P (row_pair p)) (inputPhase P p)) :
    HasPolar Q.target (afterIntegral p D) (rowPhase P p) :=
  (D.vacuum_propagation (polar_prior_rep P p (Q := Q) r h) hm).twist (post p)

theorem aligned_polar (q : Paint xs) (h : Aligned P q) :
    HasPolar (cover q.kind q.sign) (integralRep q) (rowPhase P q) := by
  induction xs with
  | nil => exact polar_start P q
  | cons z zs ih =>
    rw [Aligned] at h
    obtain ⟨D,_,_⟩ := integral_data q (P (row_pair q)) (SourceGroup q).dg
    exact (polar_step P q D (integral_prior_label q) (ih q.tail h.1) h.2).transport
      (integral_comparison q D (integral_prior_label q))

end BMSZ.Howe.SmoothTower
