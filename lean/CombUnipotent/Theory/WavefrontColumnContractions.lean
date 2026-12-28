import CombUnipotent.Theory.WavefrontColumnAverages

/-! # The two finite matrix identities for compact convolution -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

section Source
variable {K E Y : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
    (dk : Measure K) [IsFiniteMeasure dk]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (R : Evaluations K E Y) (D : FiniteSeries K E Y)
variable {W : K → K → E → (E →L[ℂ] ℂ) → ℂ}
    (hw : ∀ k t x L, W k t x L = ∑ i, D.b i t * D.d i x * L (R.ev k (D.v i)))

include hw in
theorem diagonal (x : E) (L : E →L[ℂ] ℂ) :
    (∫ k, W k k x L ∂dk) = ∑ i, D.d i x * L (fibre dk R D i) := by
  simp only [hw]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [fibre_apply,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  intro i _
  have he : Continuous (fun k ↦ R.ev k (D.v i)) :=
    R.joint.comp (continuous_const.prodMk continuous_id)
  exact (((D.cont i).mul continuous_const).mul (L.continuous.comp he)).integrable_of_hasCompactSupport
    (.of_compactSpace _)
end Source

section Target
variable {K E Y : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
    (dk : Measure K) [IsFiniteMeasure dk]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [PolynormableSpace ℂ Y] [CompleteSpace Y] [FirstCountableTopology Y]
    (R : Evaluations K E Y) (D : FiniteSeries K E Y)
variable {W : K → K → E → (E →L[ℂ] ℂ) → ℂ}
    (hw : ∀ k t x L, W k t x L = ∑ i, D.b i t * D.d i x * L (R.ev k (D.v i)))

include hw in
omit [SecondCountableTopology K] in
theorem apply_kernel (y : Y) (k : K) (L : E →L[ℂ] ℂ) :
    (∫ t, W k t (R.ev t y) L ∂dk) = ∑ i, functional dk R D i y * L (R.ev k (D.v i)) := by
  simp only [hw]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [functional_apply,integral_mul_const]
  intro i _
  have he : Continuous (fun t ↦ R.ev t y) :=
    R.joint.comp (continuous_const.prodMk continuous_id)
  exact (((D.cont i).mul ((D.d i).continuous.comp he)).mul continuous_const).integrable_of_hasCompactSupport
    (.of_compactSpace _)
end Target

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
