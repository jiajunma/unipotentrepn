import CombUnipotent.Theory.MixedIntegralPairIdentity
import CombUnipotent.Theory.MixedIntegralScalar

/-! # Scalar evaluation on the completed tensor in the mixed construction -/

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

namespace MixedParameter.Segment.Scalar
open Analysis (CompletedTensor pureTensor)
open MixedIntegral


variable {q : Bool} {xs : DualPart} {hs : xs.SortedGE}
  {p : A.Paint q (diagram xs hs)} {I : Integration q xs}
  {X : Action (GLUnitary.Group q xs)} (m : Scalar I p X)

def compactSection : X.V →L[ℂ] C(K q xs,ℂ) :=
  (ContinuousMap.compCLM ℂ ℂ (⟨Subtype.val,continuous_subtypeVal⟩ :
    C(K q xs,GLUnitary.Group q xs))).comp m.realize

variable {H : Type} [Group H] {Y : Action H} (D : Metric Y)

def residual : CompletedTensor X.V Y.V →L[ℂ] C(K q xs,D.hilbert.E) :=
  CompactPair.sectionMap m.compactSection D

theorem residual_pure (x : X.V) (y : Y.V) (k : K q xs) :
    m.residual D (pureTensor x y) k = m.realize x k • D.hilbert.embed y :=
  CompactPair.sectionMap_pure m.compactSection D x y k

theorem pair_integral (v w : CompletedTensor X.V Y.V) :
    (m.metric.product D).form.B v w =
      ∫ k, ⟪m.residual D w k,m.residual D v k⟫_ℂ ∂Measure.haar :=
  CompactPair.factor m.compactSection D Measure.haar m.metric
    (fun x y ↦ (m.formula_metric x y).2) v w

end MixedParameter.Segment.Scalar
end BMSZ.Theory
