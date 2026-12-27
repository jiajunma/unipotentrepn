import CombUnipotent.Analysis.OpenCellGeometryKernelFourier
import CombUnipotent.Analysis.TensorAssocGauge

/-! # Tensor lifting by frequency integration with a fixed Schwartz window -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology Real
open scoped NNReal SchwartzMap

open Frechet

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ E] [CompleteSpace E]
  [FirstCountableTopology E]


attribute [local instance] CompletedTensor.polynormable

namespace Rapid

variable {u : V → E}

theorem tensor_integrable (h : Rapid u) (b : 𝓢(V,ℂ)) :
    SummableIn volume (fun ξ ↦ pureTensor (h.transform ξ) (modulate ξ b)) := by
  have : PolynormableSpace ℂ 𝓢(V,ℂ) := (schwartz_withSeminorms ℂ V ℂ).toPolynormableSpace
  have : FirstCountableTopology (CompletedTensor E 𝓢(V,ℂ)) := CompletedTensor.first_countable
  let : (uniformity (CompletedTensor E 𝓢(V,ℂ))).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace (CompletedTensor E 𝓢(V,ℂ)) := UniformSpace.pseudoMetricSpace _
  apply SummableIn.of_bound (continuous_pureTensor.comp (h.transform_rapid.continuous.prodMk
    (modulate_continuous.comp (continuous_id.prodMk continuous_const)))).stronglyMeasurable
  intro r hr
  obtain ⟨p,q,hpq⟩ := Projective.completed_product_bound hr
  obtain ⟨k,t,_,ht⟩ := modulate_bound q.val q.property
  refine ⟨_,(h.transform_rapid.weighted p.val p.property k).mul_const (t b),fun ξ ↦ ?_⟩
  refine (hpq _ _).trans ((mul_le_mul_of_nonneg_left (ht ξ b) (apply_nonneg _ _)).trans_eq ?_)
  ring

def tensor (h : Rapid u) (b : 𝓢(V,ℂ)) : CompletedTensor E 𝓢(V,ℂ) :=
  (h.tensor_integrable b).integral

/-- Scalar evaluation after an arbitrary continuous tensor map. -/
theorem tensor_apply (h : Rapid u) (b : 𝓢(V,ℂ)) (x : V)
    (L : E →L[ℂ] ℂ) (T : CompletedTensor E 𝓢(V,ℂ) →L[ℂ] ℂ)
    (hT : ∀ v f, T (pureTensor v f) = f x * L v) :
    T (h.tensor b) = b x * L (u x) := by
  rw [tensor,((h.tensor_integrable b).represents T).2,← h.inversion L x,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [hT,modulate_apply]
  ring

theorem tensor_eval [T2Space E] (h : Rapid u) (b : 𝓢(V,ℂ)) (x : V)
    (T : CompletedTensor E 𝓢(V,ℂ) →L[ℂ] E)
    (hT : ∀ v f, T (pureTensor v f) = f x • v) :
    T (h.tensor b) = b x • u x := by
  by_contra hn
  obtain ⟨p,hp⟩ := (PolynormableSpace.withSeminorms ℂ E).separating_of_T1
    _ (sub_ne_zero.mpr hn)
  obtain ⟨L,_,he⟩ := norming p.property (T (h.tensor b) - b x • u x)
  have hx : L (T (h.tensor b)) = b x * L (u x) := h.tensor_apply b x L (L.comp T)
    (fun v f ↦ by rw [ContinuousLinearMap.comp_apply,hT,map_smul,smul_eq_mul])
  apply hp
  rw [← he,map_sub,hx,map_smul,smul_eq_mul,sub_self,norm_zero]

end Rapid
end BMSZ.Analysis.OpenCell.Kernel
