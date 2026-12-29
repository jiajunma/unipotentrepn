import CombUnipotent.Howe.ProjectionGrowth
import CombUnipotent.Howe.IterateTests

/-!
# The analytic induction step on a painted smooth theta lift

Use the induction hypothesis on the preceding action and the marked
cycle readings of the two current actions. The common orbit and
Lemma 10.8 are separate hypotheses. In particular no analytical
irreducibility or unitarity assumption is made on the new row.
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

variable (P : Choices) {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)

variable {C : Associated.{0} (TargetGroup p).G} {v w : MarkedCycle}

theorem painted_projection
    (s : (row_rep P p.tail).Simple) (u : Unitarizable (row_rep P p.tail))
    (a : HasOrder (cover p.tail.kind p.tail.sign) (row_rep P p.tail) (order p.tail))
    (hf : C.has (operators (row_rep P p)) v)
    (hi : C.has (operators (afterIntegral p D)) w) (hw : w ≠ 0)
    (hd : Visible (X := row_rep P p) C (rowKernel P p D)) (le : v ≤ w) :
    v = w ∧ (afterIntegral p D).Simple ∧
    (∀ N : Invariant (operators (row_rep P p)),
      MaximalIn (whole (operators (row_rep P p))) N ↔ N.val = (project P p D).ker) ∧
    (project P p D).ker = ⊥ ∧ Function.Injective D.projection ∧
    (∃ l : Action.Match (row_rep P p) (afterIntegral p D), l.f = project P p D) ∧
    (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (TargetGroup p).native.defining (operators (row_rep P p)) ∧
    HasOrder (cover p.kind p.sign) (row_rep P p) (order p) := by
  have a₀ := (prior_order P p).mpr a
  have u₀ := (prior_unitary P p).mpr u
  have t := step_unitary p D a₀ u₀
  obtain ⟨b,k⟩ := project_head P p D s t (Associated.nonzero hi hw)
  obtain ⟨l,hl,_⟩ := row_iso P p D hf hi hd le
  have hj : Function.Injective (project P p D) := hl ▸ l.top.injective
  exact ⟨le_antisymm le (row_le P p D hf hi),b,k,LinearMap.ker_eq_bot.mpr hj,
    (project_injective P p D).mp hj,⟨l,hl⟩,(simple_match l).mpr b,
    unitary_pull l t,row_genuine P p,HasOrder.pull l (step_order p D a₀)⟩

theorem painted_metric
    (a : HasOrder Q.source (prior P p) (order p.tail))
    {H : Positive.Form (prior P p).V}
    (u : Positive.UnitaryForm (fun g ↦ operators (prior P p) g) H)
    (hf : C.has (operators (row_rep P p)) v)
    (hi : C.has (operators (afterIntegral p D)) w)
    (hd : Visible (X := row_rep P p) C (rowKernel P p D)) (le : v ≤ w) :
    let L : Pairing (afterIntegral p D).V (rightStep p D).V := Pairing.reduce D.matrix.form
    let J := L.comp (project P p D).toLinearMap
    Positive.UnitaryForm (fun g ↦ operators (row_rep P p) g) (fullMetric P p D a u) ∧
    Contragredient Q.target (operators (row_rep P p)) (operators (rightStep p D)) J ∧
    Bounded (TargetGroup p).native.geometry (TargetGroup p).sig.kind.mult (order p)
      (TargetGroup p).native.profile (operators (row_rep P p)) J := by
  have h := LinearMap.ker_eq_bot.mp (row_zero P p D hf hi hd le)
  exact ⟨fullMetric_unitary P p D a u h,full_bound P p D a h⟩

theorem painted_label (r : row P p.tail = integralRow p.tail)
    (hf : C.has (operators (row_rep P p)) v)
    (hi : C.has (operators (afterIntegral p D)) w)
    (hd : Visible (X := row_rep P p) C (rowKernel P p D)) (le : v ≤ w) :
    row P p = integralRow p := by
  obtain ⟨l,_⟩ := row_iso P p D hf hi hd le
  have e := integral_comparison p D (r.symm.trans (tail_label P p))
  exact ((integral_iterates p).agrees_iff P).mpr ⟨TypeAPacket.compose l e⟩

end BMSZ.Theory.Paper.Howe
