import CombUnipotent.Analysis.NativeQuotient

/-! # First countability and completeness of open linear quotients -/

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open QuotientDual

variable {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- The kernel quotient of an open map supplies countability and completeness. -/
theorem open_quotient_frechet {F : Type} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [T2Space F]
    [FirstCountableTopology E] [ContinuousSMul ℂ E]
    (hc : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _))
    (q : E →L[ℂ] F) (ho : IsOpenMap q) (hq : Function.Surjective q) :
    FirstCountableTopology F ∧ @CompleteSpace F (IsTopologicalAddGroup.rightUniformSpace _) := by
  let N := q.ker
  let e := q.toLinearMap.quotKerEquivOfSurjective hq
  have he : Continuous e := N.isQuotientMap_mkQ.continuous_iff.mpr q.continuous
  have hi : Continuous e.symm := (ho.isQuotientMap q.continuous hq).continuous_iff.mpr (by
    change Continuous (e.symm ∘ e ∘ N.mkQ)
    simp only [Function.comp_def,e.symm_apply_apply]
    exact N.continuous_mkQ)
  let i : (E ⧸ N) ≃L[ℂ] F := ⟨e,he,hi⟩
  have := first_quotient N
  refine ⟨i.symm.toHomeomorph.isInducing.firstCountableTopology,?_⟩
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : UniformSpace (E ⧸ N) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (E ⧸ N) := isUniformAddGroup_of_addCommGroup
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  let j : (E ⧸ N) ≃ᵤ F := ⟨i.toLinearEquiv.toEquiv,i.toContinuousLinearMap.uniformContinuous,
    i.symm.toContinuousLinearMap.uniformContinuous⟩
  exact j.completeSpace_iff.mp (QuotientAddGroup.completeSpace_right _ N.toAddSubgroup)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
