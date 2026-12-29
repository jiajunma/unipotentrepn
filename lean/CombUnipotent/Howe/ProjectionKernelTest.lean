import CombUnipotent.Howe.ProjectionVisible
import CombUnipotent.Howe.ProjectionTwo

/-!
# The kernel test on the integral projections of Theorem 10.9

After the character calculation, only the central growth estimate
and the point test for the integral target are needed on a realized
row. No separate assumption about the annihilator of a simple layer
is used here. Both row twists are kept.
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

open BMSZ.AC Theory.GoodOscillator Orbit.MYD _root_.ACResult
variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (P : Choices)
  {Z : Type} {z : centerAt (atCover p) Z}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC (rowSheet p) X}
  {j : X →ₗ[ℂ] (row_rep P p).V}
  (r : RealizesFinite (atCover p) (operators (row_rep P p)) M j)
  (lo : quotientLower p (rowEquations p z))
  (c : (nativeModel (atCover p)).HarishChandra z)
  (t : AlongCenters p c)
include r lo t

theorem terminal_lower {i : Index} (a : Iterates p i)
    (h : Meets p (operators (repAt p i))) :
    row P p = i ∧ (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (TargetGroup p).native.defining (operators (row_rep P p)) ∧
    HasOrder (atCover p) (row_rep P p) (order p) ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle :=
  terminal_agreement p P a h (detects_history p P r lo c t)

variable {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)

theorem projection_lower (h : Meets p (operators (afterIntegral p D))) :
    (project P p D).ker = ⊥ ∧
    D.matrix.form.ker = differences Q.ω (inputAction p (prior P p)) ∧
    ∃ l : Action.Match (row_rep P p) (afterIntegral p D), l.f = project P p D ∧
      ∀ y, l.f (fullClass P p Q y) = D.matrix.form.ker.mkQ y := by
  obtain ⟨hf,hi⟩ := (point_criterion P p D).mp h
  have d := detects_history p P r lo c t (rowKernel P p D)
  exact ⟨row_zero P p D hf hi d le_rfl,point_radical P p D d h,row_iso P p D hf hi d le_rfl⟩

theorem metric_lower (h : Meets p (operators (afterIntegral p D)))
    (a : HasOrder Q.source (prior P p) (order p.tail))
    {H : Positive.Form (prior P p).V}
    (u : Positive.UnitaryForm (fun g ↦ operators (prior P p) g) H) :
    let L : Pairing (afterIntegral p D).V (rightStep p D).V := Pairing.reduce D.matrix.form
    let J := L.comp (project P p D).toLinearMap
    Positive.UnitaryForm (fun g ↦ operators (row_rep P p) g) (fullMetric P p D a u) ∧
    Contragredient Q.target (operators (row_rep P p)) (operators (rightStep p D)) J ∧
    Bounded (TargetGroup p).native.geometry (TargetGroup p).sig.kind.mult (order p)
      (TargetGroup p).native.profile (operators (row_rep P p)) J :=
  theta_radical_metric P p D a u (projection_lower p P r lo c t D h).2.1

end BMSZ.Theory.Paper.Howe
