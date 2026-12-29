import CombUnipotent.Howe.IntegralRowMap

/-!
# Normalized forms and the smooth dual of the row

The right quotient takes the inverse of the final character twist.
On complete tensor representatives, both the adjoint and the form
retain the normalization of the chosen Haar integral.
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
open Heisenberg.TensorIdentification

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {X Y : Action (SourceGroup p).G} {m n : Measure (SourceGroup p).G}
  [m.IsHaarMeasure] [n.IsHaarMeasure]
  (D : StepData p Q X m) (F : StepData p Q Y n)
  (f : X.V →L[ℂ] Y.V) (hf : X.Intertwines Y f)

def rightStep := GoodTower.twist (post p).inverse.val D.right

theorem step_dual :
    Contragredient Q.target (operators (afterIntegral p D)) (operators (rightStep p D))
      (show Pairing (afterIntegral p D).V (rightStep p D).V from Pairing.reduce D.matrix.form) :=
  D.pairing.twist (post p)

theorem stepMap_transpose (w : CompletedTensor F.Y.V (Model Q.dim)) :
    (step_dual p D).transpose (step_dual p F) _ (stepMap_intertwines p D F f hf)
      (F.matrix.form.flip.ker.mkQ w) =
      ((Measure.haarScalarFactor n m : ℝ) : ℂ) •
        D.matrix.form.flip.ker.mkQ (Q.tensorMap
          (D.paired.transpose F.paired f (before_intertwines p f hf)) w) := by
  apply Contragredient.dual_separates _ (step_dual p D)
  intro z
  refine ((step_dual p D).transpose_pair (step_dual p F) _ (stepMap_intertwines p D F f hf)
    z (F.matrix.form.flip.ker.mkQ w)).trans ?_
  have e := D.pairing.transpose_pair F.pairing _
    (D.integralMap_intertwines F f (before_intertwines p f hf)) z (F.matrix.form.flip.ker.mkQ w)
  exact e.symm.trans (congrArg (Pairing.reduce D.matrix.form z)
    (D.integralMap_transpose F f (before_intertwines p f hf) w))

variable {H : Form X.V} (u : UnitaryForm (fun g ↦ operators X g) H)
  (h : HasOrder Q.source X (order p.tail))

theorem before_unitary (u : UnitaryForm (fun g ↦ operators X g) H) :
    UnitaryForm (fun g ↦ operators (beforeAction p X) g)
      (show Form (beforeAction p X).V from H) :=
  twist_unitary (t := operators X) (pre p) u

def stepMetric : Form (afterIntegral p D).V :=
  D.metric (step_range p) (h.twist (pre p)) (before_unitary p u)

theorem stepMetric_unitary :
    UnitaryForm (fun g ↦ operators (afterIntegral p D) g) (stepMetric p D u h) :=
  twist_unitary (post p) (D.metric_unitary (step_range p) (h.twist (pre p)) (before_unitary p u))

theorem stepMetric_class (z w : CompletedTensor X.V (Model Q.dim)) :
    stepMetric p D u h (D.matrix.form.ker.mkQ z) (D.matrix.form.ker.mkQ w) =
      D.matrix.form w (CompletedTensor.conjMap (D.paired.realizeForm (before_unitary p u))
        conjugation z) :=
  D.metric_class (step_range p) (h.twist (pre p)) (before_unitary p u) z w

theorem stepMetric_pure (z w : X.V) (t v : Model Q.dim) :
    stepMetric p D u h (D.matrix.form.ker.mkQ (pureTensor z t))
        (D.matrix.form.ker.mkQ (pureTensor w v)) =
      ∫ g, H z ((pre p).val g • X.act g w) * Q.ω.coeff (1,g) v (bar t) ∂m :=
  D.metric_pure (step_range p) (h.twist (pre p)) (before_unitary p u) z w t v

theorem stepMetric_conjugation (z : CompletedTensor X.V (Model Q.dim)) :
    (step_dual p D).realizeForm (stepMetric_unitary p D u h) (D.matrix.form.ker.mkQ z) =
      D.matrix.form.flip.ker.mkQ (CompletedTensor.conjMap
        (D.paired.realizeForm (before_unitary p u)) conjugation z) := by
  apply Contragredient.dual_separates _ (step_dual p D)
  intro y
  obtain ⟨w,rfl⟩ := D.matrix.form.ker.mkQ_surjective y
  exact ((step_dual p D).realizeForm_value (stepMetric_unitary p D u h)
    (D.matrix.form.ker.mkQ w) (D.matrix.form.ker.mkQ z)).trans (stepMetric_class p D u h z w)

theorem stepMetric_bijective :
    Function.Bijective ((step_dual p D).realizeForm (stepMetric_unitary p D u h)) :=
  (step_dual p D).realizeForm_bijective _

theorem stepMetric_scale {K : Form Y.V} (v : UnitaryForm (fun g ↦ operators Y g) K)
    (k : HasOrder Q.source Y (order p.tail)) (he : ∀ z w, K (f z) (f w) = H z w)
    (z w : (afterIntegral p D).V) :
    stepMetric p F v k (stepMap p D F f hf z) (stepMap p D F f hf w) =
      (Measure.haarScalarFactor n m : ℝ) • stepMetric p D u h z w :=
  D.integralMap_scale F f (before_intertwines p f hf) (before_unitary p u) (before_unitary p v)
    (step_range p) (step_range p) (h.twist (pre p)) (k.twist (pre p)) he z w

end BMSZ.Howe.SmoothTower
