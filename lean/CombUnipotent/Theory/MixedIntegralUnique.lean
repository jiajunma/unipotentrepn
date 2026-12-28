import CombUnipotent.Theory.MixedIntegralMetric

/-! # Recovery of the entire fibre form from elementary pairings -/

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

variable (Q U : Hermitian (CompletedTensor X.V Y.V))

/-- Separate extension in the two slots is necessary for an arbitrary
completed tensor in the inducing fibre. -/
theorem tensor_ext (hc : Continuous (fun p : CompletedTensor X.V Y.V ×
    CompletedTensor X.V Y.V ↦ Q.B p.1 p.2))
    (hm : Continuous (fun p : CompletedTensor X.V Y.V ×
    CompletedTensor X.V Y.V ↦ U.B p.1 p.2))
    (h : ∀ (x x' : X.V) (y y' : Y.V), Q.B (pureTensor x y) (pureTensor x' y') =
      U.B (pureTensor x y) (pureTensor x' y')) (v w : CompletedTensor X.V Y.V) :
    Q.B v w = U.B v w := by
  refine CompletedTensor.induct (P := fun t ↦ Q.B t w = U.B t w) v
    (isClosed_eq (hc.comp (continuous_id.prodMk (continuous_const (y := w))))
      (hm.comp (continuous_id.prodMk (continuous_const (y := w))))) ?_ ?_
  · intro x y
    refine CompletedTensor.induct
      (P := fun t ↦ Q.B (pureTensor x y) t = U.B (pureTensor x y) t) w
      (isClosed_eq (hc.comp ((continuous_const (y := pureTensor x y)).prodMk continuous_id))
        (hm.comp ((continuous_const (y := pureTensor x y)).prodMk continuous_id))) ?_ ?_
    · intro a b
      exact h x a y b
    · intro a b ha hb
      rw [Q.add_right,U.add_right,ha,hb]
  · intro a b ha hb
    rw [Q.add,U.add,ha,hb]

end MixedIntegral

end BMSZ.Theory
