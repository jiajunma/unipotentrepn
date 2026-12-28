import CombUnipotent.Theory.MixedIntegralMetric
import CombUnipotent.Theory.MixedParameterLinearModel

/-! # The inner Haar integral for the real or quaternionic linear factor -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open MeasureTheory InducedUnitary
open scoped InnerProductSpace

namespace MixedIntegral
variable {H : Type} [_root_.Group H]

def one : HilbertMap (GoodUnitary.trivialLine H) where
  E := ℂ
  embed := ContinuousLinearMap.id ℂ ℂ
  invariant _ _ _ := rfl

def line {χ : H →* ℂ} (h : ∀ g, Complex.normSq (χ g) = 1) :
    Metric (GLUnitary.line χ) where
  form := (one (H := H)).form
  continuous := one.continuous_form
  positive z _ hz := by
    rw [one_mul]
    exact one.positive hz
  invariant g x y := GLUnitary.twist_form (ρ := MonoidHom.id H)
    (X := GoodUnitary.trivialLine H) h one.form g x y

end MixedIntegral

namespace MixedParameter.Segment.Scalar

variable {q : Bool} {xs : DualPart} {hs : xs.SortedGE}
  {p : A.Paint q (diagram xs hs)} {I : Integration q xs}
  {X : Action (GLUnitary.Group q xs)} (m : Scalar I p X)

def metric : MixedIntegral.Metric X :=
  let A := MixedIntegral.line (GLUnitary.inducing_norm q p)
  let P := m.normalized.sections.picture
  ⟨P.form A.form A.continuous _,P.continuous_form _ A.continuous _,
    P.definite _ A.continuous _ A.positive,P.invariant A.continuous A.invariant⟩

theorem formula_metric (x y : X.V) :
    Integrable (fun k : K q xs ↦ m.realize x k * conj (m.realize y k)) Measure.haar ∧
    m.metric.form.B x y = ∫ k : K q xs, m.realize x k * conj (m.realize y k) ∂Measure.haar := by
  let A := MixedIntegral.line (GLUnitary.inducing_norm q p)
  let P := m.normalized.sections.picture
  have he : P.coefficient A.form x y =
      fun k : K q xs ↦ m.realize x k * conj (m.realize y k) := by
    funext k
    change ⟪m.realize y k,m.realize x k⟫_ℂ = _
    exact RCLike.inner_apply _ _
  rw [← he]
  exact ⟨P.integrable _ A.continuous _ x y,rfl⟩

end MixedParameter.Segment.Scalar

end BMSZ.Theory
