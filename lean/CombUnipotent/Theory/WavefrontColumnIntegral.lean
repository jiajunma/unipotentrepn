import CombUnipotent.Theory.WavefrontColumnUniform

/-! # Continuity of a scalar-valued integral of linear maps on a Fréchet space -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {P : Type} [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
    (dp : Measure P) [IsFiniteMeasureOnCompacts dp]
    {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
    (L : P → E →L[ℂ] ℂ) (hc : ∀ x, Continuous (fun z ↦ L z x))
    {f : P → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)

include hc hf hs in
omit [IsUniformAddGroup E] [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E] in
theorem scalar (x : E) : Integrable (fun z ↦ f z * L z x) dp :=
  (hf.mul (hc x)).integrable_of_hasCompactSupport (hs.mul_right)

def pairing (hc : ∀ x, Continuous (fun z ↦ L z x)) (hf : Continuous f)
    (hs : HasCompactSupport f) : E →ₗ[ℂ] ℂ where
  toFun x := ∫ z, f z * L z x ∂dp
  map_add' x y := by
    simp only [map_add,mul_add]
    exact integral_add (scalar dp L hc hf hs x) (scalar dp L hc hf hs y)
  map_smul' c x := by
    simp only [RingHom.id_apply,map_smul,smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

def probe (hc : ∀ x, Continuous (fun z ↦ L z x)) (hf : Continuous f)
    (hs : HasCompactSupport f) : E →L[ℂ] ℂ where
  toLinearMap := pairing dp L hc hf hs
  cont := by
    apply continuous_of_continuousAt_zero (pairing dp L hc hf hs)
    apply continuousAt_of_dominated (F := fun x z ↦ f z * L z x)
      (Eventually.of_forall fun x ↦ (scalar dp L hc hf hs x).aestronglyMeasurable)
      _ (hf.integrable_of_hasCompactSupport hs).norm
    · exact Eventually.of_forall fun z ↦ (continuous_const.mul (L z).continuous).continuousAt
    filter_upwards [compact_probes L hc hs.isCompact] with x hx
    exact Eventually.of_forall fun z ↦ by
      by_cases hz : f z = 0
      · simp [hz]
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hx z (subset_tsupport f hz))

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
