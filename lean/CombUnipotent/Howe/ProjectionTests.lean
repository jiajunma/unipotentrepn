import CombUnipotent.Howe.ProjectionCharacter

/-! # Tests for the normalized projection and the two twisted actions -/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open BMSZ BMSZ.Theory BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower Theory.InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
open Heisenberg.TensorIdentification Orbit
open scoped Classical

theorem theta_positive_head_test {S A : ClassicalGroup} {Q : SchrödingerPair S A} {X : Action A.G}
    {m : Measure A.G} [m.IsHaarMeasure] (D : IntegralModel Q X m)
    (s : X.Simple) (u : Unitarizable X)
    (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)
    (ho : Overconvergent S A (operators X) D.J) :
    (∃ x t y v, (∫ g, D.J (X.act g x) y * Q.ω.coeff (1,g) t v ∂m) ≠ 0) ↔
    Unitarizable D.left ∧ D.left.Simple ∧
    ∀ N : Invariant (full Q.ω (operators X)), MaximalIn (whole (full Q.ω (operators X))) N ↔
      N.val = D.projection.ker := by
  constructor
  · intro h
    exact positive_head D s u hs ho (D.nonzero_iff.mpr h)
  · intro h
    exact D.nonzero_iff.mp h.2.1.1

theorem theta_weighted_squeeze {v w c : MarkedCycle} (W : MarkedCycle →+ ℤ)
    (pos : ∀ t : MarkedCycle, 0 ≤ t → t ≠ 0 → 0 < W t)
    (proj : w ≤ v) (upper : v ≤ c) (lower : W c ≤ W w) :
    v = c ∧ w = c := by
  have h0 : 0 ≤ c - w := sub_nonneg.mpr (proj.trans upper)
  have hz : c - w = 0 := by
    by_contra h
    have hp := pos (c - w) h0 h
    rw [map_sub] at hp
    exact not_lt_of_ge (sub_nonpos.mpr lower) hp
  have hcw : c = w := sub_eq_zero.mp hz
  have hcv : c ≤ v := by
    rw [hcw]
    exact proj
  exact ⟨le_antisymm upper hcv, hcw.symm⟩

theorem theta_radical_metric (P : Choices) {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
    {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
    {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)
    (a : HasOrder Q.source (prior P p) (order p.tail))
    {H : Positive.Form (prior P p).V}
    (u : Positive.UnitaryForm (fun g ↦ operators (prior P p) g) H)
    (e : D.matrix.form.ker = differences Q.ω (inputAction p (prior P p))) :
    let L : Pairing (afterIntegral p D).V (rightStep p D).V := Pairing.reduce D.matrix.form
    let J := L.comp (project P p D).toLinearMap
    Positive.UnitaryForm (fun g ↦ operators (row_rep P p) g) (fullMetric P p D a u) ∧
    Contragredient Q.target (operators (row_rep P p)) (operators (rightStep p D)) J ∧
    Bounded (TargetGroup p).native.geometry (TargetGroup p).sig.kind.mult (order p)
      (TargetGroup p).native.profile (operators (row_rep P p)) J := by
  have hinj : Function.Injective (project P p D) :=
    (project_injective P p D).mpr ((D.injective_iff).mpr e)
  exact ⟨fullMetric_unitary P p D a u hinj, full_bound P p D a hinj⟩

end BMSZ.Theory.Paper.Howe
