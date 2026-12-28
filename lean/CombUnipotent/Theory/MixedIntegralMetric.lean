import CombUnipotent.Theory.InducedUnitaryLevi

/-! # The Hilbert realization of a specified inducing form -/

noncomputable section

namespace BMSZ.Theory
open Orbit Analysis.Positive
open scoped Classical ComplexConjugate

open MeasureTheory
open Analysis (CompletedTensor pureTensor)
open InducedUnitary
open scoped InnerProductSpace

namespace MixedIntegral

variable {G H J : Type} [_root_.Group G] [_root_.Group H] [_root_.Group J]
  {X : Action G} {Y : Action H} {Z : Action J}

/-- An invariant form in packet convention, linear in its first argument. -/
structure Metric (X : Action G) where
  form : Hermitian X.V
  continuous : Continuous (fun p : X.V × X.V ↦ form.B p.1 p.2)
  positive : form.Definite 1 ⊤
  invariant : ∀ g x y, form.B (X.act g x) (X.act g y) = form.B x y

namespace Metric
variable (A : Metric X) (B : Metric Y)

include A in
theorem unitary : UnitaryLift.Unitarizable X :=
  ⟨A.form,A.continuous,A.positive,A.invariant⟩

abbrev reversedForm := reversed_unitary A.continuous A.positive A.invariant

def hilbert : HilbertMap X where
  E := A.reversedForm.space.H
  embed := ⟨A.reversedForm.space.embed,UnitaryForm.Space.continuous A.reversedForm _⟩
  invariant g x y := (A.reversedForm.space.pair _ _).trans
    ((A.invariant g y x).trans (A.reversedForm.space.pair x y).symm)

theorem inner (x y : X.V) : ⟪A.hilbert.embed x,A.hilbert.embed y⟫_ℂ = A.form.B y x :=
  A.reversedForm.space.pair x y

theorem nonzero {x : X.V} (hx : x ≠ 0) : A.hilbert.embed x ≠ 0 := by
  intro h
  apply hx
  apply A.positive.ne Submodule.mem_top
  rw [← A.inner,h,inner_zero_left]

abbrev product := A.hilbert.product B.hilbert

theorem pure (x x' : X.V) (y y' : Y.V) :
    (A.product B).form.B (pureTensor x y) (pureTensor x' y') =
      A.form.B x x' * B.form.B y y' := by
  exact (A.hilbert.project_inner B.hilbert x' x y' y).trans
    (congrArg₂ (· * ·) (A.inner _ _) (B.inner _ _))

end Metric
end MixedIntegral

end BMSZ.Theory
