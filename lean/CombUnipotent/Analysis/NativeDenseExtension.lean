import CombUnipotent.Analysis.TensorQuotientGauge
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-! # Extending a linear map controlled by a seminorm on its dense image -/

noncomputable section
namespace BMSZ.Analysis.Positive.Matching
open UniformSpace Topology
open scoped NNReal

variable {E W H : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup W] [Module ℂ W]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem controlled_continuous (L : E →ₗ[ℂ] H) {p : Seminorm ℂ E}
    (hp : Continuous p) (h : ∀ x, ‖L x‖ ≤ p x) : Continuous L := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  change Filter.Tendsto ((normSeminorm ℂ H).comp L) (𝓝 0) (𝓝 0)
  simpa only [map_zero] using
    (Seminorm.continuous_of_le (p := (normSeminorm ℂ H).comp L) hp h).tendsto 0

variable [CompleteSpace H] [ContinuousConstSMul ℂ E]

theorem extend_dense (k : W →ₗ[ℂ] E) (hk : Function.Injective k) (hd : DenseRange k)
    (L : W →ₗ[ℂ] H) {p : Seminorm ℂ E} (hp : Continuous p)
    (h : ∀ x, ‖L x‖ ≤ p (k x)) :
    ∃ T : E →L[ℂ] H, (∀ x, T (k x) = L x) ∧ ∀ y, ‖T y‖ ≤ p y := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup k.range := k.range.toAddSubgroup.isUniformAddGroup
  let e := LinearEquiv.ofInjective k hk
  let i := k.range.subtypeL
  have hi : DenseRange i := by
    intro x
    refine closure_mono ?_ (hd x)
    rintro _ ⟨w,rfl⟩
    exact ⟨e w,rfl⟩
  have hu : IsUniformInducing i := isUniformEmbedding_subtypeVal.isUniformInducing
  let f := L.comp e.symm.toLinearMap
  have hf : Continuous f := by
    apply controlled_continuous f (p := p.comp i.toLinearMap) (hp.comp i.continuous)
    intro z
    obtain ⟨w,rfl⟩ := e.surjective z
    change ‖L (e.symm (e w))‖ ≤ p (k w)
    rw [e.symm_apply_apply]
    exact h w
  let R : k.range →L[ℂ] H := ⟨f,hf⟩
  let T := R.extend i
  have he (x) : T (k x) = L x := by
    change R.extend i (i (e x)) = L x
    rw [R.extend_eq hi hu]
    exact congrArg L (e.symm_apply_apply _)
  refine ⟨T,he,fun y ↦ hd.induction_on (p := fun z ↦ ‖T z‖ ≤ p z) y
    (isClosed_le T.continuous.norm hp) (fun w ↦ ?_)⟩
  rw [he]
  exact h w

end BMSZ.Analysis.Positive.Matching
