import CombUnipotent.Howe.IterateProperties

/-!
# Existence and continuation of integral iterations

At a nonempty row the oscillator and the Haar measure can both be
specified after the preceding steps have been taken.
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

variable {xs : DualPart} {x : ℕ} {j : Index}

theorem continue_integral (p : Paint (x :: xs)) (h : Iterates p.tail j)
    (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
    (m : Measure (SourceGroup p).G) [m.IsHaarMeasure] :
    ∃ D : StepData p Q (sourceAt p j) m, 0 < D.c ∧ D.InputBound (order p.tail) ∧
      Overconvergent (TargetGroup p) (SourceGroup p) (inputAction p (sourceAt p j)) D.J ∧
      Iterates p (resultAt p (afterIntegral p D)) := by
  obtain ⟨D,hc,hb⟩ := step_exists p Q m ((source_order p).mpr h.bound)
  exact ⟨D,hc,hb,D.over (step_range p) hb,h.extend D⟩

theorem integral_exists (p : Paint xs) : ∃ i, Iterates p i := by
  induction xs with
  | nil => exact ⟨seed p,(iterates_start p _).mpr rfl⟩
  | cons y ys ih =>
    obtain ⟨j,h⟩ := ih p.tail
    obtain ⟨D,_,_,_,hd⟩ := continue_integral p h (standard (row_pair p)) (SourceGroup p).dg
    exact ⟨_,hd⟩

theorem integral_quotient (P : Choices) (p : Paint xs) :
    ∃ i, Iterates p i ∧ (row_rep P p).Quotient (repAt p i) ∧
      CasselmanWallach (cover p.kind p.sign) (operators (repAt p i)) ∧
      Genuine (groupAt p.kind p.sign).native.defining (operators (repAt p i)) ∧
      Unitarizable (repAt p i) ∧ HasOrder (cover p.kind p.sign) (repAt p i) (order p) ∧
      ((repAt p i).Simple ↔ Nontrivial (repAt p i).V) := by
  obtain ⟨i,h⟩ := integral_exists p
  exact ⟨i,h,h.quotient P,h.smooth,h.genuine,h.unitary,h.bound,h.simple_iff⟩

variable (p : Paint (x :: xs)) {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (sourceAt p j) m)

theorem next_nonzero (h : Iterates p.tail j)
    (n : Nontrivial (repAt p (resultAt p (afterIntegral p D))).V) :
    (repAt p.tail j).Simple :=
  h.simple_iff.mpr ((source_nonzero p).mp
    (D.prior_nonzero ((nontrivial_match (chosenStep p D)).mpr n)))

theorem next_simple_test (h : Iterates p.tail j) :
    (repAt p (resultAt p (afterIntegral p D))).Simple ↔ ∃ x u y v,
      (∫ k, D.J (inputAction p (sourceAt p j) k x) y * Q.ω.coeff (1,k) u v ∂m) ≠ 0 :=
  (h.extend D).simple_iff.trans ((nontrivial_match (chosenStep p D)).symm.trans D.nonzero_iff)

end BMSZ.Howe.SmoothTower
