import CombUnipotent.Theory.MixedIntegralPairIntegral

/-! # Recovering the full tensor form by the scalar compact integral -/

noncomputable section
namespace BMSZ.Theory.MixedIntegral
open MeasureTheory Analysis InducedUnitary
open scoped Classical ComplexConjugate InnerProductSpace

namespace CompactPair
variable {G H K : Type} [Group G] [Group H]
    {X : Action G} {Y : Action H}
    [TopologicalSpace K] [CompactSpace K]
    (s : X.V →L[ℂ] C(K,ℂ)) (D : Metric Y)
variable [MeasurableSpace K] [OpensMeasurableSpace K]
    (μ : Measure K) [IsFiniteMeasureOnCompacts μ]

variable (A : Metric X)
    (he : ∀ x y, A.form.B x y = ∫ k, s x k * conj (s y k) ∂μ)

include he in
theorem on_simple (x x' : X.V) (y y' : Y.V) :
    (A.product D).form.B (pureTensor x y) (pureTensor x' y') =
      (average s D μ).B (pureTensor x y) (pureTensor x' y') := by
  rw [A.pure,he,← integral_mul_const]
  change _ = ∫ k, kernel s D _ _ k ∂μ
  apply integral_congr_ae
  filter_upwards with k
  rw [kernel,sectionMap_pure,sectionMap_pure,inner_smul_left,inner_smul_right,D.inner]
  ring

include he in
theorem factor (v w : CompletedTensor X.V Y.V) :
    (A.product D).form.B v w = ∫ k, kernel s D v w k ∂μ :=
  tensor_ext (X := X) (Y := Y) _ (average s D μ) (A.product D).continuous_form
    (continuous_average s D μ) (on_simple s D μ A he) v w

end CompactPair
end BMSZ.Theory.MixedIntegral
