import CombUnipotent.Theory.WavefrontColumnActual
import CombUnipotent.Theory.WavefrontColumnRule

/-! # The two finite sets of vectors and covectors in the trace pair -/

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

omit [CompleteSpace E] in
theorem can_average (i : D.J) :
    Frechet.SummableIn dk (fun k ↦ D.b i k • R.ev k (D.v i)) := by
  let : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have he : Continuous (fun k ↦ R.ev k (D.v i)) :=
    R.joint.comp (continuous_const.prodMk continuous_id)
  exact .of_compact ((D.cont i).smul he) (.of_compactSpace _)

def fibre (i : D.J) : E := (can_average dk R D i).integral

theorem fibre_apply (i : D.J) (L : E →L[ℂ] ℂ) :
    L (fibre dk R D i) = ∫ k, D.b i k * L (R.ev k (D.v i)) ∂dk := by
  simpa only [fibre,map_smul,smul_eq_mul] using ((can_average dk R D i).represents L).2
end Source

section Target
variable {K E Y : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
    (dk : Measure K) [IsFiniteMeasure dk]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [PolynormableSpace ℂ Y] [CompleteSpace Y] [FirstCountableTopology Y]
    (R : Evaluations K E Y) (D : FiniteSeries K E Y)

def functional (i : D.J) : Y →L[ℂ] ℂ :=
  probe dk (fun k ↦ (D.d i).comp (R.ev k))
    (fun y ↦ (D.d i).continuous.comp (R.joint.comp ((continuous_const (y := y)).prodMk continuous_id)))
    (D.cont i) (.of_compactSpace _)

omit [SecondCountableTopology K] in
theorem functional_apply (i : D.J) (y : Y) :
    functional dk R D i y = ∫ k, D.b i k * D.d i (R.ev k y) ∂dk := rfl

end Target

variable {K E Y : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
    (dk : Measure K) [IsFiniteMeasure dk]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
    [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [PolynormableSpace ℂ Y] [CompleteSpace Y] [FirstCountableTopology Y]
    (R : Evaluations K E Y) (D : FiniteSeries K E Y)

theorem same_trace :
    (∑ i, functional dk R D i (D.v i)) = ∑ i, D.d i (fibre dk R D i) :=
  Finset.sum_congr rfl fun i _ ↦ (fibre_apply dk R D i (D.d i)).symm

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
