import CombUnipotent.Howe.Strict
import CombUnipotent.Analysis.OpenCellInductionTensor

/-!
# Continuous lifts of bilinear maps through injections

For a continuous injection from a Fréchet space, continuity after
composition implies continuity of a linear map by the closed graph
theorem. For a bilinear map apply this separately, then use uniform
boundedness on the maps associated to a convergent sequence.
-/

noncomputable section
namespace BMSZ.Howe.Tensor
open Analysis Analysis.OpenCell Filter Topology

variable {E F W V : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [CompleteSpace E] [T2Space E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [T2Space V]
  (q : W →L[ℂ] V) (hq : Function.Injective q)

include hq in
theorem continuous_lift (f : E →ₗ[ℂ] W) (h : Continuous fun x ↦ q (f x)) : Continuous f := by
  have hc : IsClosed (f.graph : Set (E × W)) := by
    have he : (f.graph : Set (E × W)) = {z | q z.2 = q (f z.1)} := by
      ext z
      rw [SetLike.mem_coe,LinearMap.mem_graph_iff,Set.mem_ofPred_eq,hq.eq_iff]
    rw [he]
    exact isClosed_eq (q.continuous.comp continuous_snd) (h.comp continuous_fst)
  have ho : Function.Surjective (fun z : f.graph ↦ z.val.1) := fun x ↦ ⟨⟨(x,f x),rfl⟩,rfl⟩
  apply ((projection_open hc ho).isQuotientMap (continuous_fst.comp continuous_subtypeVal)
    ho).continuous_iff.mpr
  exact (continuous_snd.comp continuous_subtypeVal).congr fun z ↦ z.prop

include hq in
theorem bilinear_lift (b : E →ₗ[ℂ] F →ₗ[ℂ] W)
    (h : Continuous fun z : E × F ↦ q (b z.1 z.2)) :
    Continuous fun z : E × F ↦ b z.1 z.2 := by
  have hr (x : E) : Continuous (b x) :=
    continuous_lift q hq _ (h.comp (continuous_const.prodMk continuous_id))
  have hl (y : F) : Continuous (b.flip y) :=
    continuous_lift q hq _ (h.comp (continuous_id.prodMk continuous_const))
  have := frechet_baire F
  refine continuous_iff_seqContinuous.mpr ?_
  intro z a hz
  let f (n : ℕ) : F →L[ℂ] W := ⟨b (z n).1,hr _⟩
  have ht (y : F) : Tendsto (fun n ↦ f n y) atTop (𝓝 (b a.1 y)) :=
    ((hl y).tendsto _).comp ((continuous_fst.tendsto a).comp hz)
  have he : Equicontinuous (fun n y ↦ f n y) :=
    (PolynormableSpace.banach_steinhaus (𝓕 := f)
      (fun y ↦ (ht y).isVonNBounded_range ℂ)).equicontinuous
  refine (ht a.2).congr_uniformity ?_
  rw [tendsto_def]
  intro D hD
  filter_upwards [((continuous_snd.tendsto a).comp hz).eventually (he a.2 D hD)] with n hn
  exact hn n

end BMSZ.Howe.Tensor
