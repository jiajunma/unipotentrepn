import CombUnipotent.Howe.StepPrior
import CombUnipotent.Howe.OneRow

/-!
# Two rows

All hypotheses at the predecessor now follow from the single-row
theorem, including when the two lengths coincide. Nonvanishing and
injectivity have separate tests.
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

variable (P : Choices) {x y : ℕ} (p : Paint [x,y])
  (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
  (m : Measure (SourceGroup p).G) [m.IsHaarMeasure]

theorem two_exists :
    ∃ D : StepData p Q (prior P p) m, 0 < D.c ∧ D.InputBound (order p.tail) ∧
      Overconvergent (TargetGroup p) (SourceGroup p) (inputAction p (prior P p)) D.J :=
  row_exists P p Q m (one_row P p.tail).2.2.2

variable (D : StepData p Q (prior P p) m)

theorem two_rows :
    (row_rep P p).Quotient (afterIntegral p D) ∧
    CasselmanWallach (cover p.kind p.sign) (operators (afterIntegral p D)) ∧
    Genuine (TargetGroup p).native.defining (operators (afterIntegral p D)) ∧
    Unitarizable (afterIntegral p D) ∧
    HasOrder (cover p.kind p.sign) (afterIntegral p D) (order p) ∧
    ((afterIntegral p D).Simple ↔ Nontrivial (afterIntegral p D).V) := by
  obtain ⟨b,u,_,a⟩ := one_row P p.tail
  exact row_integral P p Q m a u b D

theorem two_nonzero :
    (afterIntegral p D).Simple ↔ ∃ w u z v,
      (∫ k, D.J (inputAction p (prior P p) k w) z * Q.ω.coeff (1,k) u v ∂m) ≠ 0 :=
  (two_rows P p Q m D).2.2.2.2.2.trans D.nonzero_iff

theorem two_agreement (n : Nontrivial (afterIntegral p D).V) :
    ((row_rep P p).Simple ↔ Unitarizable (row_rep P p)) ∧
    (Unitarizable (row_rep P p) ↔ Nonempty (Action.Match (row_rep P p) (afterIntegral p D))) ∧
    (Nonempty (Action.Match (row_rep P p) (afterIntegral p D)) ↔
      ∀ z ∉ differences Q.ω (inputAction p (prior P p)), ∃ w v,
        D.matrix.form z (pureTensor w v) ≠ 0) := by
  have a := tail_smooth P p
  have := a.poly
  have e := tail_label P p
  obtain ⟨_,_,_,u,_,h⟩ := two_rows P p Q m D
  have s := h.mpr n
  have t := row_unitary_iff P p D a e (one_row P p.tail).1 u n
  have r := same_iff P p D a e s
  exact ⟨(row_simple_iff P p D a e s).trans t.symm,t.trans r.symm,r.trans D.detects_iff⟩

theorem two_full_order (h : Function.Injective D.projection) :
    HasOrder (cover p.kind p.sign) (row_rep P p) (order p) := by
  have a := tail_smooth P p
  have := a.poly
  exact HasOrder.pull (rowIdentification P p D a (tail_label P p) h)
    (two_rows P p Q m D).2.2.2.2.1

end BMSZ.Howe.SmoothTower
