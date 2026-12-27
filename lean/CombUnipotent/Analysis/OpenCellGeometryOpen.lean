import CombUnipotent.Analysis.OpenCellGeometryCutoff
import CombUnipotent.Analysis.QuotientDualRecognition

/-! # The Fréchet open mapping step for Lemmas 7.6 and 7.8 -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open Topology Filter

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E] [FirstCountableTopology E] [CompleteSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℂ F] [FirstCountableTopology F] [BaireSpace F] [T2Space F]

omit [ContinuousSMul ℂ E] [Module ℂ E] in
theorem frechet_baire (E : Type*) [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
    [FirstCountableTopology E] [CompleteSpace E] : BaireSpace E := by
  let : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace E := UniformSpace.pseudoMetricSpace E
  infer_instance

/-- Open mapping for a surjective linear map from a Fréchet space.
The codomain need only be first countable, Hausdorff and Baire. -/
theorem open_of_surjective (q : E →L[ℂ] F) (hs : Function.Surjective q) : IsOpenMap q := by
  let N := q.ker
  have : IsClosed (N : Set E) := q.isClosed_ker
  have : FirstCountableTopology (E ⧸ N) := QuotientDual.first_quotient _
  let : UniformSpace (E ⧸ N) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (E ⧸ N) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (E ⧸ N) := QuotientAddGroup.completeSpace_right E N.toAddSubgroup
  let e := q.toLinearMap.quotKerEquivOfSurjective hs
  have he : Continuous e := N.isQuotientMap_mkQ.continuous_iff.mpr q.continuous
  have hc : Continuous e.symm.toLinearMap := by
    apply QuotientDual.continuous_of_graph
    intro x y z hz hy
    apply e.injective
    have h := (he.tendsto _).comp hy
    simp only [LinearEquiv.coe_toLinearMap,Function.comp_def,e.apply_symm_apply] at h ⊢
    exact tendsto_nhds_unique hz h
  exact (TensorQuotient.open_surjective_of_lift q hs.denseRange _ hc
    (fun x ↦ LinearMap.quotKerEquivOfSurjective_symm_apply _ _ x)).1

end BMSZ.Analysis.OpenCell
