import CombUnipotent.Analysis.TensorQuotientBasis

/-!
# Topology of the completed projective tensor product

The extended seminorms are cofinal among the neighborhoods of zero.
The source may have a nontrivial intersection of the seminorm kernels.
-/

noncomputable section
namespace BMSZ.Analysis
open UniformSpace Filter
open scoped Topology

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

theorem TensorQuotient.polynormable_completion [UniformSpace E] [IsUniformAddGroup E]
    [UniformContinuousConstSMul ℂ E] [PolynormableSpace ℂ E] :
    PolynormableSpace ℂ (Completion E) := by
  let P : SeminormFamily ℂ (Completion E) (Projective.Index E) := fun p ↦ completedGauge p.prop
  suffices WithSeminorms P from this.toPolynormableSpace
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun p ↦ tendsto_iff_comap.mp ?_) ?_
  · simpa only [map_zero] using (continuous_completedGauge p.prop).tendsto 0
  intro s hs
  obtain ⟨t,ht,hc,hsub⟩ := exists_mem_nhds_isClosed_subset hs
  have h : (fun x : E ↦ (↑x : Completion E)) ⁻¹' t ∈ 𝓝 0 :=
    (Completion.continuous_coe E).continuousAt.preimage_mem_nhds (by simpa using ht)
  obtain ⟨p,hp,hs'⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp h
  have hh (x : Completion E) : x ∈ t ∨ 1 ≤ completedGauge hp x := by
    refine Completion.induction_on x (hc.union
      (isClosed_le continuous_const (continuous_completedGauge hp))) ?_
    intro a
    rw [completedGauge_coe]
    exact or_iff_not_imp_left.mpr fun hn ↦ le_of_not_gt fun ha ↦
      hn (hs' (p.mem_ball_zero.mpr ha))
  apply mem_iInf_of_mem (⟨p,hp⟩ : Projective.Index E)
  apply mem_comap.mpr
  refine ⟨Set.Iio 1,gt_mem_nhds one_pos,fun x hx ↦ hsub ?_⟩
  exact (hh x).resolve_right (not_le_of_gt hx)

variable [TopologicalSpace E] [TopologicalSpace F]

theorem CompletedTensor.polynormable : PolynormableSpace ℂ (CompletedTensor E F) := by
  have : PolynormableSpace ℂ (Projective E F) := Projective.topology.toPolynormableSpace
  exact TensorQuotient.polynormable_completion

theorem CompletedTensor.first_countable
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    [PolynormableSpace ℂ E] [PolynormableSpace ℂ F]
    [FirstCountableTopology E] [FirstCountableTopology F] :
    FirstCountableTopology (CompletedTensor E F) := by
  have : FirstCountableTopology (Projective E F) := Projective.first_countable
  exact TensorQuotient.first_countable_completion

end BMSZ.Analysis
