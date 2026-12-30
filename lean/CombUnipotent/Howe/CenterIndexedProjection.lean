import CombUnipotent.Howe.CenterIndexedHistory
import CombUnipotent.Howe.CenterNativeProjection

/-!
# The smooth projection with the original single-group center equations

Only the dimension inequality over the displayed equations and the
geometric point test are needed after the initial group models and
the chosen integral. In the three height-two cases use the available
point theorem on this same target.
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

open GoodOscillator BMSZ.Howe.CenterTransfer BMSZ.Howe.JointTest

open BMSZ.AC Orbit.MYD _root_.ACResult
open GoodCoinvariant GoodParameter

variable {L : LocalData} {M : Models} (b : Catalog L M) (t : LieModels b)
  {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (P : Choices)

/-- The elements in the PBW lower bound are the images of the
catalog indices minus their original half-neutral scalars. -/
theorem catalog_equations :
    rowEquations p (paintedCenter b t p) =
      Set.range fun k ↦ toMatrix (atCover p)
        (catalogChart b t p.kind p.sign (parameter p).valid ((paintedFormAt b p).center.incl k)) -
        algebraMap ℂ (matrixEnvelope p) ((paintedFormAt b p).center.character (x :: xs) k) := rfl

variable (lo : quotientLower p (rowEquations p (paintedCenter b t p)))

include lo

theorem catalog_detects (U : Invariant (operators (row_rep P p))) :
    Visible (X := row_rep P p) (paintCycles p) U := by
  obtain ⟨_,⟨r,_⟩,_⟩ := row_coordinates p P
  exact detects_from_lower p P r lo (catalog_character b t p P) U

theorem catalog_terminal {i : Index} (a : Iterates p i)
    (h : Meets p (operators (repAt p i))) :
    row P p = i ∧ (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (TargetGroup p).native.defining (operators (row_rep P p)) ∧
    HasOrder (atCover p) (row_rep P p) (order p) ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle :=
  terminal_agreement p P a h (catalog_detects b t p P lo)

variable {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)

theorem catalog_projection (h : Meets p (operators (afterIntegral p D))) :
    (project P p D).ker = ⊥ ∧
    D.matrix.form.ker = differences Q.ω (inputAction p (prior P p)) ∧
    ∃ l : Action.Match (row_rep P p) (afterIntegral p D), l.f = project P p D ∧
      ∀ y, l.f (fullClass P p Q y) = D.matrix.form.ker.mkQ y := by
  obtain ⟨_,a⟩ := catalog_standard b t p.kind p.sign (parameter p).valid
  exact standard_projection (standard_from_catalog b t) p P a lo D h

theorem catalog_metric (h : Meets p (operators (afterIntegral p D)))
    (a : HasOrder Q.source (prior P p) (order p.tail))
    {H : Positive.Form (prior P p).V}
    (u : Positive.UnitaryForm (fun g ↦ operators (prior P p) g) H) :
    let J := (Pairing.reduce D.matrix.form).comp (project P p D).toLinearMap
    Positive.UnitaryForm (fun g ↦ operators (row_rep P p) g) (fullMetric P p D a u) ∧
    Contragredient Q.target (operators (row_rep P p)) (operators (rightStep p D)) J ∧
    Bounded (TargetGroup p).native.geometry (TargetGroup p).sig.kind.mult (order p)
      (TargetGroup p).native.profile (operators (row_rep P p)) J :=
  theta_radical_metric P p D a u (catalog_projection b t p P lo D h).2.1

omit lo in
theorem catalog_two {y : ℕ} (q : Paint [x,y])
    (hl : quotientLower q (rowEquations q (paintedCenter b t q)))
    (k : q.kind = .Dstar ∨ (q.kind = .D ∧ q.sign.1 = q.sign.2) ∨
      (q.kind = .M ∧ x ≠ y ∧ AdjacentSigns q)) :
    row P q = integralRow q ∧ (row_rep P q).Simple ∧ Unitarizable (row_rep P q) ∧
    Genuine (TargetGroup q).native.defining (operators (row_rep P q)) ∧
    HasOrder (atCover q) (row_rep P q) (order q) ∧
    (paintCycles q).has (operators (row_rep P q)) q.cycle ∧
    (paintCycles q).has (operators (integralRep q)) q.cycle :=
  two_agree q P k (catalog_detects b t q P hl)

omit lo in
theorem catalog_two_projection {y : ℕ} (q : Paint [x,y])
    (hl : quotientLower q (rowEquations q (paintedCenter b t q)))
    (k : q.kind = .Dstar ∨ (q.kind = .D ∧ q.sign.1 = q.sign.2) ∨
      (q.kind = .M ∧ x ≠ y ∧ AdjacentSigns q))
    {R : SchrödingerPair (TargetGroup q) (SourceGroup q)}
    {n : Measure (SourceGroup q).G} [n.IsHaarMeasure] (E : StepData q R (prior P q) n) :
    (project P q E).ker = ⊥ ∧
    E.matrix.form.ker = differences R.ω (inputAction q (prior P q)) ∧
    ∃ l : Action.Match (row_rep P q) (afterIntegral q E), l.f = project P q E ∧
      ∀ w, l.f (fullClass P q R w) = E.matrix.form.ker.mkQ w :=
  catalog_projection b t q P hl E (two_points P q E k (catalog_detects b t q P hl))

end BMSZ.Theory.Paper.Howe
