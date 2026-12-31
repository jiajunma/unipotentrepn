import CombUnipotent.Analysis.OpenCellGeometryKernelRapid

/-! # Fourier transformation and inversion for weak Schwartz functions -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology Real
open scoped NNReal SchwartzMap

open FourierTransform Frechet
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ E] [CompleteSpace E]
  [FirstCountableTopology E]


namespace Rapid

variable {u : V → E}

omit [CompleteSpace E] in
theorem fourier_data (h : Rapid u) :
    Dominated volume (fun ξ x : V ↦ phase (-ξ) x • u x) := by
  let : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace E := UniformSpace.pseudoMetricSpace E
  refine ⟨fun ξ ↦ ((phase_continuous.comp ((continuous_const (y := -ξ)).prodMk
    continuous_id)).smul h.continuous).stronglyMeasurable,fun p hp ↦ ?_⟩
  refine ⟨fun x ↦ p (u x),by simpa using h.weighted p hp 0,fun ξ x ↦ ?_⟩
  rw [map_smul_eq_mul,phase_norm,one_mul]

def transform (h : Rapid u) : V → E := h.fourier_data.average

theorem transform_apply (h : Rapid u) (L : E →L[ℂ] ℂ)
    {f : 𝓢(V,ℂ)} (hf : ∀ x, L (u x) = f x) (ξ : V) :
    L (h.transform ξ) = 𝓕 f ξ := by
  rw [← SchwartzMap.fourier_coe,Real.fourier_eq]
  refine (((h.fourier_data.summable ξ).represents L).2).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul,hf,phase,inner_neg_left,real_inner_comm ξ x,Circle.smul_def]

theorem transform_rapid (h : Rapid u) : Rapid h.transform := by
  constructor
  · exact h.fourier_data.continuous fun x ↦ (phase_continuous.comp
      (continuous_neg.prodMk (continuous_const (y := x)))).smul continuous_const
  · intro L
    obtain ⟨f,hf⟩ := h.test L
    exact ⟨𝓕 f,h.transform_apply L hf⟩

theorem inversion (h : Rapid u) (L : E →L[ℂ] ℂ) (x : V) :
    (∫ ξ, phase ξ x * L (h.transform ξ)) = L (u x) := by
  obtain ⟨f,hf⟩ := h.test L
  have he : (𝓕⁻ (𝓕 f)) x = f x := by rw [fourierInv_fourier_eq]
  rw [← SchwartzMap.fourierInv_coe,Real.fourierInv_eq] at he
  simp only [Circle.smul_def,smul_eq_mul] at he
  simp only [h.transform_apply L hf,hf,phase]
  exact he

end Rapid
end BMSZ.Analysis.OpenCell.Kernel
