import CombUnipotent.Analysis.TensorMap
import CombUnipotent.Analysis.FormQuotient

/-!
# Open linear surjections and Hausdorff completion

The inverse lands in the quotient by the kernel of the completed map.
This quotient is complete for first countable source groups.
-/

noncomputable section
namespace BMSZ.Analysis.TensorQuotient
open UniformSpace

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

section
variable [TopologicalSpace E] [TopologicalSpace F] [IsTopologicalAddGroup E] [T2Space F]

/-- A continuous inverse modulo the kernel on a dense range suffices. -/
theorem open_surjective_of_lift (q : E →L[ℂ] F) (hd : DenseRange q)
    (T : F → E ⧸ q.ker) (ht : Continuous T) (he : ∀ x, T (q x) = q.ker.mkQ x) :
    IsOpenMap q ∧ Function.Surjective q := by
  let N := q.ker
  let S := N.liftQ q.toLinearMap le_rfl
  have hs : Continuous S := N.isQuotientMap_mkQ.continuous_iff.mpr q.continuous
  have hi : S ∘ T = id :=
    hd.equalizer (hs.comp ht) continuous_id (funext fun x ↦ by
      rw [Function.comp_apply,Function.comp_apply,he]; rfl)
  have hl (y : F) (x : E) (h : N.mkQ x = T y) : q x = y := by
    change S (N.mkQ x) = y
    rw [h]
    exact congrFun hi y
  constructor
  · intro s h
    have heq : q '' s = T ⁻¹' (N.mkQ '' s) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,(he x).symm⟩
      · rintro ⟨x,hx,he'⟩
        exact ⟨x,hx,hl y x he'⟩
    rw [heq]
    exact (N.isOpenMap_mkQ s h).preimage ht
  · intro y
    obtain ⟨x,hx⟩ := N.mkQ_surjective (T y)
    exact ⟨x,hl y x hx⟩

end

variable [UniformSpace E] [IsUniformAddGroup E] [UniformContinuousConstSMul ℂ E]
  [UniformSpace F] [IsUniformAddGroup F] [UniformContinuousConstSMul ℂ F]

theorem dense_completion (q : E →L[ℂ] F) (hq : Function.Surjective q) :
    DenseRange q.completion := by
  intro y
  apply closure_mono _ (Completion.denseRange_coe y)
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,rfl⟩ := hq x
  exact ⟨↑a,ContinuousLinearMap.completion_apply_coe q a⟩

omit [Module ℂ E] [UniformContinuousConstSMul ℂ E] in
theorem first_countable_completion [FirstCountableTopology E] :
    FirstCountableTopology (Completion E) := by
  let : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace E := UniformSpace.pseudoMetricSpace E
  infer_instance

/-- No continuous right inverse of the original map is required. -/
theorem completion_open_surjective [FirstCountableTopology E]
    (q : E →L[ℂ] F) (hq : Function.Surjective q) (ho : IsOpenMap q) :
    IsOpenMap q.completion ∧ Function.Surjective q.completion := by
  let N := q.completion.ker
  have : IsClosed (N : Set (Completion E)) := q.completion.isClosed_ker
  have : FirstCountableTopology (Completion E) := first_countable_completion
  let : UniformSpace (Completion E ⧸ N) :=
    IsTopologicalAddGroup.rightUniformSpace (Completion E ⧸ N)
  have : IsUniformAddGroup (Completion E ⧸ N) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Completion E ⧸ N) :=
    QuotientAddGroup.completeSpace_right (Completion E) N.toAddSubgroup
  have : T2Space (Completion E ⧸ N) := inferInstance
  have hk : q.ker ≤ N.comap (Completion.toComplL : E →L[ℂ] Completion E).toLinearMap := by
    intro x hx
    change q.completion (↑x) = 0
    rw [ContinuousLinearMap.completion_apply_coe,show q x = 0 from hx,Completion.coe_zero]
  let T := (q.ker.mapQ N (Completion.toComplL : E →L[ℂ] Completion E).toLinearMap hk).comp
    (q.toLinearMap.quotKerEquivOfSurjective hq).symm.toLinearMap
  have he (x : E) : T (q x) = N.mkQ (↑x) := by
    change q.ker.mapQ N _ hk ((q.toLinearMap.quotKerEquivOfSurjective hq).symm
      (q.toLinearMap x)) = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  have hc : Continuous T := by
    rw [(ho.isQuotientMap q.continuous hq).continuous_iff]
    rw [show T ∘ q = N.mkQ ∘ (fun x : E ↦ (↑x : Completion E)) from funext he]
    exact N.continuous_mkQ.comp (Completion.continuous_coe E)
  have hu := uniformContinuous_of_continuousAt_zero T hc.continuousAt
  refine open_surjective_of_lift _ (dense_completion q hq)
    (Completion.extension T) Completion.continuous_extension ?_
  intro x
  refine Completion.induction_on x
    (isClosed_eq (Completion.continuous_extension.comp q.completion.continuous) N.continuous_mkQ)
    (fun z ↦ ?_)
  rw [ContinuousLinearMap.completion_apply_coe,Completion.extension_coe hu,he]

end BMSZ.Analysis.TensorQuotient
