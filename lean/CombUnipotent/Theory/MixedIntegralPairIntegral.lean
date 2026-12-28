import CombUnipotent.Theory.MixedIntegralPairCompletion

/-! # Inner Haar form on the completed inducing space -/

noncomputable section
namespace BMSZ.Theory.MixedIntegral
open Orbit MeasureTheory Analysis InducedUnitary
open scoped Classical ComplexConjugate InnerProductSpace

namespace CompactPair
variable {G H K : Type} [Group G] [Group H]
    {X : Action G} {Y : Action H}
    [TopologicalSpace K] [CompactSpace K]
    (s : X.V →L[ℂ] C(K,ℂ)) (D : Metric Y)
variable [MeasurableSpace K] [OpensMeasurableSpace K]
    (μ : Measure K) [IsFiniteMeasureOnCompacts μ]

def kernel (v w : CompletedTensor X.V Y.V) (k : K) : ℂ :=
  ⟪sectionMap s D w k,sectionMap s D v k⟫_ℂ

omit [MeasurableSpace K] [OpensMeasurableSpace K] in
theorem continuous_kernel (v w : CompletedTensor X.V Y.V) :
    Continuous (kernel s D v w) :=
  (sectionMap s D w).continuous.inner (sectionMap s D v).continuous

theorem integrable_kernel (v w : CompletedTensor X.V Y.V) :
    Integrable (kernel s D v w) μ :=
  (continuous_kernel s D v w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def average : Hermitian (CompletedTensor X.V Y.V) where
  B v w := ∫ k, kernel s D v w k ∂μ
  add v w z := by
    simp only [kernel,map_add,add_apply,inner_add_right]
    exact integral_add (integrable_kernel s D μ v z) (integrable_kernel s D μ w z)
  smul c v w := by
    simp only [kernel,map_smul,smul_apply,inner_smul_right,integral_const_mul]
  herm v w := by
    rw [← integral_conj]
    simp only [kernel,inner_conj_symm]

theorem continuous_average :
    Continuous (fun t : CompletedTensor X.V Y.V × CompletedTensor X.V Y.V ↦
      (average s D μ).B t.1 t.2) := by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support
    (f := fun t : CompletedTensor X.V Y.V × CompletedTensor X.V Y.V ↦
      kernel s D t.1 t.2) (isCompact_univ (X := K))
  · apply Continuous.continuousOn
    unfold kernel
    exact (((sectionMap s D).continuous.comp (continuous_snd.comp continuous_fst)).eval
      continuous_snd).inner
      (((sectionMap s D).continuous.comp (continuous_fst.comp continuous_fst)).eval
        continuous_snd)
  exact fun _ k _ h ↦ (h (Set.mem_univ k)).elim

end CompactPair
end BMSZ.Theory.MixedIntegral
