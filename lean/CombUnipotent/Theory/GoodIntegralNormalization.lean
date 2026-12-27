import CombUnipotent.Theory.GoodIntegralRows

/-! # Independence of the recursive metric from auxiliary dual spaces and seminorms -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

variable {S A : Stage} {n : ℕ} {X : Smooth A} {T : Theta S X n}
  {b : Witness X} {I : T.Integral b}

theorem same_metric {c : Witness X} {J : T.Integral c} {v w : Witness T.rep}
    (h : Descends I v) (k : Descends J w) (e : metric b = metric c) :
    metric v = metric w := by
  have he (x y) := LinearMap.congr_fun (LinearMap.congr_fun e x) y
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro d
  obtain ⟨x,rfl⟩ := (differences T.Ω T.input).mkQ_surjective a
  obtain ⟨y,rfl⟩ := (differences T.Ω T.input).mkQ_surjective d
  change metric v (project T x) (project T y) = metric w (project T x) (project T y)
  rw [h,k]
  have H : ∀ z t, realize J.matrix.form (conjMap c.conjugation conjugation) z t =
      1 * realize I.matrix.form (conjMap b.conjugation conjugation) z t := by
    apply Metric.extend 1 (realize_continuous I.matrix.continuous_form _)
      (realize_continuous J.matrix.continuous_form _)
    intro u v u' v'
    simp only [realize_apply,conjMap_pure,J.matrix.formula,I.matrix.formula,one_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    exact congrArg (· * _) (he u (T.input g u')).symm
  exact ((H x y).trans (one_mul _)).symm

/-- The auxiliary dual and the charts used to majorize an integral
may vary from one witness to another. -/
structure Normalization (M : LiftPlan) where
  w : ∀ {xs : DualPart} (p : Paint xs), Witness (M.rep p)
  base : ∀ p : Paint [], metric (w p) = metric (seed M p)
  row : ∀ {n : ℕ} {xs : DualPart} (p : Paint (n :: xs)),
    ∃ I : (M.next p).Integral (w p.tail), Descends I (w p)

def canonical (M : LiftPlan) : Normalization M where
  w := chain M
  base p := congrArg metric (initial M p)
  row p := ⟨(integral M p).some,step M p _⟩

theorem Normalization.unique {M : LiftPlan} (u v : Normalization M)
    {xs : DualPart} (p : Paint xs) : metric (u.w p) = metric (v.w p) := by
  induction xs with
  | nil => exact (u.base p).trans (v.base p).symm
  | cons n xs ih =>
    obtain ⟨_,h⟩ := u.row p
    obtain ⟨_,k⟩ := v.row p
    exact same_metric h k (ih p.tail)

end BMSZ.Theory.GoodIntegral
