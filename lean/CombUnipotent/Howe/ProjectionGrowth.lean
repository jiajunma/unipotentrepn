import CombUnipotent.Howe.ProjectionEquality

/-!
# Convergence, the prescribed positive form and the exact growth order

At the predecessor use the same contragredient as the given matrix
integral. At the target pull the actual integral form and the reduced
pairing back to the full row. Evaluate the form on tensor classes with
the chosen Haar measure and the incoming determinant twist.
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

variable (a : HasOrder Q.source (prior P p) (order p.tail))

include a in
theorem prior_bounds :
    0 < ActualMargins.first (TargetGroup p).sig (SourceGroup p).sig (order p.tail) ∧
    D.InputBound (order p.tail) ∧
    Overconvergent (TargetGroup p) (SourceGroup p) (inputAction p (prior P p)) D.J ∧
    (SourceGroup p).sig.kind.nu (SourceGroup p).sig.dim + (SourceGroup p).sig.kind.extra ≤
      (TargetGroup p).sig.dim := by
  have h := D.input_iff.mpr (a.twist (pre p))
  exact ⟨IntegralModel.margin (step_range p),h,D.over (step_range p) h,(step_range p).margins.2.2.1⟩

include a in
theorem right_bound :
    let L : Pairing (afterIntegral p D).V (rightStep p D).V := Pairing.reduce D.matrix.form
    Bounded (TargetGroup p).native.geometry (TargetGroup p).sig.kind.mult (order p)
      (TargetGroup p).native.profile (operators (afterIntegral p D)) L :=
  ((post p).bounded (operators D.left) (Pairing.reduce D.matrix.form)).mpr
    (D.reduced_bound (step_range p) (prior_bounds P p D a).2.1)

include a in
theorem full_bound (hi : Function.Injective (project P p D)) :
    let L : Pairing (afterIntegral p D).V (rightStep p D).V := Pairing.reduce D.matrix.form
    let J := L.comp (project P p D).toLinearMap
    Contragredient Q.target (operators (row_rep P p)) (operators (rightStep p D)) J ∧
    Bounded (TargetGroup p).native.geometry (TargetGroup p).sig.kind.mult (order p)
      (TargetGroup p).native.profile (operators (row_rep P p)) J := by
  have := (tail_smooth P p).poly
  let l := rowIdentification P p D (tail_smooth P p) (tail_label P p)
    ((project_injective P p D).mp hi)
  exact same_bound (W := rightStep p D) l (step_dual p D) (right_bound P p D a)

variable {H : Positive.Form (prior P p).V}
  (u : Positive.UnitaryForm (fun g ↦ operators (prior P p) g) H)

def fullMetric : Positive.Form (row_rep P p).V :=
  transported (project P p D) (stepMetric p D u a)

theorem fullMetric_unitary (hi : Function.Injective (project P p D)) :
    Positive.UnitaryForm (fun g ↦ operators (row_rep P p) g) (fullMetric P p D a u) :=
  pull_unitary (stepMetric_unitary p D u a) hi (project_equivariant P p D)

theorem fullMetric_class (z w : CompletedTensor (prior P p).V (Model Q.dim)) :
    fullMetric P p D a u (fullClass P p Q z) (fullClass P p Q w) =
      D.matrix.form w (CompletedTensor.conjMap (D.paired.realizeForm (before_unitary p u))
        conjugation z) := by
  change stepMetric p D u a (project P p D (fullClass P p Q z))
    (project P p D (fullClass P p Q w)) = _
  rw [project_class,project_class]
  exact stepMetric_class p D u a z w

theorem fullMetric_pure (z w : (prior P p).V) (t v : Model Q.dim) :
    fullMetric P p D a u (fullClass P p Q (pureTensor z t)) (fullClass P p Q (pureTensor w v)) =
      ∫ g, H z ((pre p).val g • (prior P p).act g w) * Q.ω.coeff (1,g) v (bar t) ∂m := by
  change stepMetric p D u a (project P p D (fullClass P p Q (pureTensor z t)))
    (project P p D (fullClass P p Q (pureTensor w v))) = _
  rw [project_class,project_class]
  exact stepMetric_pure p D u a z w t v

end BMSZ.Theory.Paper.Howe
