import CombUnipotent.Analysis.TensorQuotientMap
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The kernel of an open surjection after completion

No exactness theorem for nuclear Fréchet spaces is used. An open
surjection of the algebraic factors gives a kernel equal to the
closure of the preceding image in the completed projective tensor.
-/

noncomputable section
namespace BMSZ.Analysis.StarClosure
open UniformSpace

section Completion
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [UniformSpace E] [IsUniformAddGroup E] [UniformContinuousConstSMul ℂ E]
  [UniformSpace F] [IsUniformAddGroup F] [UniformContinuousConstSMul ℂ F]

/-- Any closed submodule containing the image of the original kernel
also contains the entire kernel of the completed quotient. -/
theorem kernel_le [FirstCountableTopology E] (q : E →L[ℂ] F)
    (hs : Function.Surjective q) (ho : IsOpenMap q) (N : Submodule ℂ (Completion E))
    (hn : IsClosed (N : Set (Completion E))) (hk : ∀ x, q x = 0 → (↑x : Completion E) ∈ N) :
    q.completion.ker ≤ N := by
  have : FirstCountableTopology (Completion E) := TensorQuotient.first_countable_completion
  let : UniformSpace (Completion E ⧸ N) :=
    IsTopologicalAddGroup.rightUniformSpace (Completion E ⧸ N)
  have : IsUniformAddGroup (Completion E ⧸ N) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Completion E ⧸ N) :=
    QuotientAddGroup.completeSpace_right (Completion E) N.toAddSubgroup
  have : T2Space (Completion E ⧸ N) := inferInstance
  have he : q.ker ≤ N.comap (Completion.toComplL : E →L[ℂ] Completion E).toLinearMap :=
    fun x hx ↦ hk x hx
  let T := (q.ker.mapQ N (Completion.toComplL : E →L[ℂ] Completion E).toLinearMap he).comp
    (q.toLinearMap.quotKerEquivOfSurjective hs).symm.toLinearMap
  have hT (x : E) : T (q x) = N.mkQ (↑x) := by
    change q.ker.mapQ N _ he ((q.toLinearMap.quotKerEquivOfSurjective hs).symm
      (q.toLinearMap x)) = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  have hc : Continuous T := by
    rw [(ho.isQuotientMap q.continuous hs).continuous_iff]
    rw [show T ∘ q = N.mkQ ∘ (fun x : E ↦ (↑x : Completion E)) from funext hT]
    exact N.continuous_mkQ.comp (Completion.continuous_coe E)
  have hu := uniformContinuous_of_continuousAt_zero T hc.continuousAt
  have heq (x : Completion E) : Completion.extension T (q.completion x) = N.mkQ x := by
    refine Completion.induction_on x
      (isClosed_eq (Completion.continuous_extension.comp q.completion.continuous) N.continuous_mkQ)
      (fun z ↦ ?_)
    rw [ContinuousLinearMap.completion_apply_coe,Completion.extension_coe hu,hT]
  intro x hx
  have h0 := heq x
  rw [show q.completion x = 0 from hx,← map_zero q.completion,heq,map_zero] at h0
  exact (Submodule.Quotient.mk_eq_zero N).mp h0.symm

end Completion

section Tensor
variable {E U W T : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]
  [TopologicalSpace E] [TopologicalSpace U] [TopologicalSpace W] [TopologicalSpace T]
  [IsTopologicalAddGroup E] [IsTopologicalAddGroup W] [IsTopologicalAddGroup T]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ W] [ContinuousConstSMul ℂ T]
  [FirstCountableTopology E] [FirstCountableTopology W]

/-- Right exactness up to closure. No closed image assumption on the
preceding tensor map, and no splitting assumption on the original factors. -/
theorem tensor_kernel (i : U →L[ℂ] W) (p : W →L[ℂ] T)
    (hs : Function.Surjective p) (ho : IsOpenMap p) (he : p.ker = i.range) :
    (CompletedTensor.map (ContinuousLinearMap.id ℂ E) p).ker =
      (CompletedTensor.map (ContinuousLinearMap.id ℂ E) i).range.topologicalClosure := by
  let e := ContinuousLinearMap.id ℂ E
  let q := CompletedTensor.map e p
  let j := CompletedTensor.map e i
  have h₀ : Function.Exact i.toLinearMap p.toLinearMap := by
    intro x
    change x ∈ p.ker ↔ x ∈ i.range
    rw [he]
  have h₁ : Function.Exact (Projective.op e i) (Projective.op e p) := lTensor_exact E h₀ hs
  apply le_antisymm
  · have : FirstCountableTopology (Projective E W) := Projective.first_countable
    apply kernel_le (Projective.op e p) (Projective.op_surjective e p Function.surjective_id hs)
      (Projective.op_open e p Function.surjective_id hs (fun s h ↦ by simpa [e]) ho) _
      j.range.isClosed_topologicalClosure
    intro x hx
    obtain ⟨z,rfl⟩ := (h₁ x).mp hx
    exact j.range.le_topologicalClosure ⟨(↑z : CompletedTensor E U),
      ContinuousLinearMap.completion_apply_coe (Projective.op e i) z⟩
  · apply Submodule.topologicalClosure_minimal _ _ q.isClosed_ker
    rintro _ ⟨x,rfl⟩
    change q (j x) = 0
    refine CompletedTensor.induct (P := fun z ↦ q (j z) = 0) x
      (isClosed_eq (q.continuous.comp j.continuous) continuous_const) ?_ ?_
    · intro u v
      have hv : p (i v) = 0 := h₀.apply_apply_eq_zero v
      simp only [q,j,CompletedTensor.map_pure,hv]
      simp [pureTensor]
    · intro u v hu hv
      rw [map_add,map_add,hu,hv,add_zero]

end Tensor
end BMSZ.Analysis.StarClosure
