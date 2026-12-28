import CombUnipotent.Theory.MixedIntegralOuter
import CombUnipotent.Theory.MixedIntegralUnique
import CombUnipotent.Theory.MixedIntegralScalar

/-! # The metaplectic twist preserves the entire inducing form -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open InducedUnitary
open Analysis (CompletedTensor pureTensor)

namespace MixedIntegral

variable {q : Bool} {xs : DualPart} {H : Type} [_root_.Group H]

/-- Forget the genuine twist on vectors only. The deck action still
enters the covariance and descent of sections. -/
def forget (hr : q = false) (X : Action (GLUnitary.Group q xs)) (Y : Action H) :
    CompletedTensor (GLUnitary.covered hr X).V Y.V ≃L[ℂ] CompletedTensor X.V Y.V := by
  subst q
  exact ContinuousLinearEquiv.refl ℂ _

variable
  {X : Action (GLUnitary.Group q xs)} {Y : Action H}
  (A : Metric X) (hr : q = false) (B : Metric Y)

def Metric.covered : Metric (GLUnitary.covered hr X) := by
  subst q
  refine ⟨A.form,A.continuous,A.positive,?_⟩
  intro g x y
  exact (GLUnitary.twist_form (ρ := GLUnitary.projection (GoodUnitary.Slots xs))
    (X := X) GLUnitary.chi_norm A.form g x y).trans (A.invariant _ _ _)

set_option maxHeartbeats 400000 in
theorem Metric.same_product (v w : CompletedTensor (GLUnitary.covered hr X).V Y.V) :
    ((A.covered hr).product B).form.B v w =
      (A.product B).form.B (forget hr X Y v) (forget hr X Y w) := by
  subst q
  refine tensor_ext (X := X) (Y := Y) _ _ ((A.covered rfl).product B).continuous_form
    (A.product B).continuous_form ?_ v w
  exact fun x x' y y' ↦ ((A.covered rfl).pure B x x' y y').trans
    (A.pure B x x' y y').symm

end MixedIntegral

end BMSZ.Theory
